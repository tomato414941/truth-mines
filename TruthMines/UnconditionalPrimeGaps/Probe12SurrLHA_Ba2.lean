import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_bxc2_p0 : List (List Int) := [
  [
    Int.ofNat 10549989965706467, Int.negSucc 16623149835687016, Int.ofNat 6430312251542662, Int.ofNat 2680243026160911, Int.negSucc 6074823350140860, Int.ofNat 4230515747375474, Int.negSucc 823890801302759, Int.negSucc 1113998923749745,
    Int.ofNat 1090371588938908, Int.negSucc 256429232704024, Int.negSucc 322124790223790, Int.ofNat 405883704954006, Int.negSucc 254031380133520, Int.ofNat 110739369117705, Int.negSucc 39848353232633, Int.ofNat 13335821529463,
    Int.negSucc 3341472371650, Int.negSucc 49957813200, Int.ofNat 329674099526, Int.ofNat 59266728715, Int.negSucc 118133064977, Int.negSucc 2936812941, Int.ofNat 44338267757, Int.negSucc 7510989476,
    Int.negSucc 17419942527, Int.ofNat 6880961796, Int.ofNat 7025207214, Int.negSucc 4691588984, Int.negSucc 2997506098, Int.ofNat 3205117533, Int.ofNat 1408582454, Int.negSucc 2292444061,
    Int.negSucc 726720416, Int.ofNat 1548224322, Int.ofNat 427642924, Int.negSucc 920477644, Int.negSucc 289158975, Int.ofNat 482264513, Int.ofNat 198430334, Int.negSucc 232763587,
    Int.negSucc 124622849, Int.ofNat 111488840, Int.ofNat 70503439, Int.negSucc 58549790, Int.negSucc 35694469, Int.ofNat 36142823, Int.ofNat 13487730, Int.negSucc 23870595,
    Int.ofNat 725842, Int.ofNat 12364560, Int.negSucc 6206127, Int.negSucc 2375527, Int.ofNat 3831533, Int.negSucc 1453198, Int.negSucc 285529, Int.ofNat 648961,
    Int.negSucc 390684, Int.ofNat 101303, Int.ofNat 19037, Int.negSucc 32737, Int.ofNat 19663, Int.negSucc 7688, Int.ofNat 2161, Int.negSucc 421,
    Int.ofNat 16, Int.ofNat 25, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1839703128760039, Int.ofNat 1411203991265017, Int.ofNat 3394290427162590, Int.negSucc 6709403649598933, Int.ofNat 6235110601015214, Int.negSucc 3052076642131871, Int.negSucc 61106829756290, Int.ofNat 1323148116594595,
    Int.negSucc 938735076716001, Int.ofNat 97388019518544, Int.ofNat 367576749582683, Int.negSucc 379247450071643, Int.ofNat 217851543181667, Int.negSucc 89470853771863, Int.ofNat 31142605050405, Int.negSucc 10281552012110,
    Int.ofNat 2355378041624, Int.ofNat 249792486021, Int.negSucc 303744729449, Int.negSucc 77418242397, Int.ofNat 107730175639, Int.ofNat 9722642598, Int.negSucc 41210258199, Int.ofNat 4211183249,
    Int.ofNat 16953967089, Int.negSucc 5416323666, Int.negSucc 7317621968, Int.ofNat 4345270704, Int.ofNat 2859487332, Int.negSucc 2973470474, Int.negSucc 1098639244, Int.ofNat 1835075038,
    Int.ofNat 787805593, Int.negSucc 1104473139, Int.negSucc 807949596, Int.ofNat 684683355, Int.ofNat 683235518, Int.negSucc 428427821, Int.negSucc 455946241, Int.ofNat 255801900,
    Int.ofNat 256370297, Int.negSucc 141764804, Int.negSucc 129412406, Int.ofNat 75405136, Int.ofNat 60388925, Int.negSucc 41901580, Int.negSucc 23796262, Int.ofNat 24674323,
    Int.ofNat 3793769, Int.negSucc 12070862, Int.ofNat 4291792, Int.ofNat 2260873, Int.negSucc 3304176, Int.ofNat 1439405, Int.ofNat 301778, Int.negSucc 663278,
    Int.ofNat 342924, Int.negSucc 86825, Int.negSucc 17475, Int.ofNat 33065, Int.negSucc 18046, Int.ofNat 6997, Int.negSucc 2013, Int.ofNat 348,
    Int.negSucc 12, Int.negSucc 23, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 19271572292305066, Int.ofNat 31334691599021105, Int.negSucc 14631364177892184, Int.negSucc 1075572288057192, Int.ofNat 8233752259465975, Int.negSucc 6883773309529762, Int.ofNat 2223237443320976, Int.ofNat 972207586532879,
    Int.negSucc 1441749038043279, Int.ofNat 516323966902135, Int.ofNat 284620444829587, Int.negSucc 478018995812857, Int.ofNat 325008677367306, Int.negSucc 147979593821414, Int.ofNat 53990119435828, Int.negSucc 18131131388591,
    Int.ofNat 4888492802246, Int.negSucc 235569749571, Int.negSucc 400683874211, Int.negSucc 23331492479, Int.ofNat 139894247673, Int.negSucc 11110369283, Int.negSucc 49558468479, Int.ofNat 13179130301,
    Int.ofNat 18855760884, Int.negSucc 9597920977, Int.negSucc 7501375452, Int.ofNat 6402309910, Int.ofNat 2612473132, Int.negSucc 4055651418, Int.negSucc 805313139, Int.ofNat 2479376566,
    Int.ofNat 574076070, Int.negSucc 1532035140, Int.negSucc 690074636, Int.ofNat 970750932, Int.ofNat 629647463, Int.negSucc 606132478, Int.negSucc 432858247, Int.ofNat 354944185,
    Int.ofNat 245503453, Int.negSucc 191770911, Int.negSucc 123790310, Int.ofNat 99324185, Int.ofNat 56895102, Int.negSucc 53432077, Int.negSucc 20589052, Int.ofNat 29842765,
    Int.ofNat 677005, Int.negSucc 13328032, Int.ofNat 6253827, Int.ofNat 1751542, Int.negSucc 3759337, Int.ofNat 1900819, Int.ofNat 153693, Int.negSucc 703962,
    Int.ofNat 408767, Int.negSucc 120423, Int.negSucc 8897, Int.ofNat 33619, Int.negSucc 19692, Int.ofNat 7815, Int.negSucc 2244, Int.ofNat 369,
    Int.ofNat 4, Int.negSucc 34, Int.ofNat 17, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4615329998337862, Int.negSucc 3844732874479036, Int.negSucc 7617069761426904, Int.ofNat 15664035901824925, Int.negSucc 14802870857271359, Int.ofNat 7457550443074518, Int.negSucc 111013887973442, Int.negSucc 2988334960648426,
    Int.ofNat 2211609726058704, Int.negSucc 289250544488178, Int.negSucc 810729948809974, Int.ofNat 864358550163803, Int.negSucc 502103556708357, Int.ofNat 206105562733471, Int.negSucc 70786757518966, Int.ofNat 23269207089457,
    Int.negSucc 5632916597704, Int.negSucc 367876426239, Int.ofNat 699574335730, Int.ofNat 122359272238, Int.negSucc 239592652456, Int.negSucc 5808129663, Int.ofNat 89799436453, Int.negSucc 15674698254,
    Int.negSucc 35127808165, Int.ofNat 14212095019, Int.ofNat 14064849968, Int.negSucc 9663342161, Int.negSucc 5903089726, Int.ofNat 6603690218, Int.ofNat 2655998140, Int.negSucc 4707785936,
    Int.negSucc 1280290339, Int.ofNat 3165279794, Int.ofNat 721016084, Int.negSucc 1883943469, Int.negSucc 493190014, Int.ofNat 996991974, Int.ofNat 346779343, Int.negSucc 488927850,
    Int.negSucc 219120229, Int.ofNat 236736065, Int.ofNat 121950262, Int.negSucc 123013026, Int.negSucc 59026449, Int.ofNat 72920947, Int.ofNat 19436893, Int.negSucc 45335823,
    Int.ofNat 4667613, Int.ofNat 21830414, Int.negSucc 12380581, Int.negSucc 3471466, Int.ofNat 6803811, Int.negSucc 2769080, Int.negSucc 368456, Int.ofNat 1086227,
    Int.negSucc 677942, Int.ofNat 182915, Int.ofNat 26986, Int.negSucc 51661, Int.ofNat 30660, Int.negSucc 11404, Int.ofNat 2820, Int.negSucc 359,
    Int.negSucc 100, Int.ofNat 83, Int.negSucc 32, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14965197811039431, Int.negSucc 26602451655951020, Int.ofNat 18066751804866021, Int.negSucc 7895202779429053, Int.negSucc 120592894300463, Int.ofNat 3902088130994743, Int.negSucc 3830266581314875, Int.ofNat 1900326592955650,
    Int.negSucc 99625062716949, Int.negSucc 687814049379069, Int.ofNat 648427925218944, Int.negSucc 337056695003596, Int.ofNat 108575906216568, Int.negSucc 20316840266682, Int.ofNat 2597034040918, Int.negSucc 536244539615,
    Int.negSucc 665552609530, Int.ofNat 835039424633, Int.negSucc 218422177597, Int.negSucc 135590988833, Int.ofNat 82744134320, Int.ofNat 27858370852, Int.negSucc 35798794724, Int.negSucc 2449685051,
    Int.ofNat 16085925879, Int.negSucc 2800228294, Int.negSucc 7266807972, Int.ofNat 3191831925, Int.ofNat 2895542084, Int.negSucc 2355125011, Int.negSucc 1128750375, Int.ofNat 1504961443,
    Int.ofNat 781327122, Int.negSucc 978235762, Int.negSucc 756216727, Int.ofNat 671511611, Int.ofNat 607857962, Int.negSucc 452352492, Int.negSucc 383933101, Int.ofNat 279441647,
    Int.ofNat 201604206, Int.negSucc 155273723, Int.negSucc 92865565, Int.ofNat 79471672, Int.ofNat 37886624, Int.negSucc 39291769, Int.negSucc 11715394, Int.ofNat 18627116,
    Int.ofNat 49137, Int.negSucc 6790122, Int.ofNat 2918357, Int.ofNat 572108, Int.negSucc 1471655, Int.ofNat 848493, Int.ofNat 32165, Int.negSucc 266082,
    Int.ofNat 122079, Int.negSucc 27879, Int.negSucc 3688, Int.ofNat 8118, Int.negSucc 1922, Int.negSucc 503, Int.ofNat 744, Int.negSucc 491,
    Int.ofNat 204, Int.negSucc 69, Int.ofNat 20, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5794907616869269, Int.ofNat 5953401979938103, Int.ofNat 6338416890449490, Int.negSucc 15754883906440735, Int.ofNat 16282702782722633, Int.negSucc 9583108631099907, Int.ofNat 1815969000572809, Int.ofNat 2340370717458604,
    Int.negSucc 2497995706808996, Int.ofNat 947286731569293, Int.ofNat 258342954357044, Int.negSucc 569601435763351, Int.ofNat 392769005059399, Int.negSucc 174625878490114, Int.ofNat 61024462288109, Int.negSucc 20003736125333,
    Int.ofNat 5486869523470, Int.negSucc 227516158202, Int.negSucc 542794952969, Int.ofNat 18009113364, Int.ofNat 160156317445, Int.negSucc 23975254931, Int.negSucc 52276534581, Int.ofNat 17618927597,
    Int.ofNat 18547442705, Int.negSucc 11172925343, Int.negSucc 6909231889, Int.ofNat 6865054452, Int.ofNat 2242533641, Int.negSucc 4073053494, Int.negSucc 702358919, Int.ofNat 2416366259,
    Int.ofNat 605800958, Int.negSucc 1514771783, Int.negSucc 735150114, Int.ofNat 979522186, Int.ofNat 651516702, Int.negSucc 608657991, Int.negSucc 441272845, Int.ofNat 348021293,
    Int.ofNat 252555028, Int.negSucc 183574299, Int.negSucc 132551884, Int.ofNat 94738069, Int.ofNat 65822581, Int.negSucc 53160889, Int.negSucc 27497763, Int.ofNat 32682014,
    Int.ofNat 3904051, Int.negSucc 16691484, Int.ofNat 6402618, Int.ofNat 3223089, Int.negSucc 4771983, Int.ofNat 2083874, Int.ofNat 375360, Int.negSucc 959064,
    Int.ofNat 540082, Int.negSucc 146187, Int.negSucc 22330, Int.ofNat 50858, Int.negSucc 30655, Int.ofNat 12783, Int.negSucc 4093, Int.ofNat 952,
    Int.negSucc 149, Int.ofNat 0, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10033921440868784, Int.ofNat 20233478535920412, Int.negSucc 19288156046135602, Int.ofNat 14898674324625237, Int.negSucc 7273168201217103, Int.negSucc 281259782445123, Int.ofNat 4298663933126899, Int.negSucc 4102543813681191,
    Int.ofNat 1752666138096613, Int.ofNat 292392961717983, Int.negSucc 1017545540178680, Int.ofNat 808579693384282, Int.negSucc 394232581057147, Int.ofNat 138322598391035, Int.negSucc 42795616036591, Int.ofNat 14061053404304,
    Int.negSucc 2958282420267, Int.negSucc 899935860019, Int.ofNat 666769235110, Int.ofNat 152856940527, Int.negSucc 216841202063, Int.negSucc 14499000989, Int.ofNat 79695936386, Int.negSucc 11033989203,
    Int.negSucc 30777638023, Int.ofNat 11218409892, Int.ofNat 12336283273, Int.negSucc 7807090393, Int.negSucc 5276075306, Int.ofNat 5465859826, Int.ofNat 2378068543, Int.negSucc 3884273647,
    Int.negSucc 1096511662, Int.ofNat 2503253320, Int.ofNat 590208690, Int.negSucc 1395683223, Int.negSucc 412845159, Int.ofNat 688551281, Int.ofNat 306085502, Int.negSucc 319326935,
    Int.negSucc 201776889, Int.ofNat 151762587, Int.ofNat 115359703, Int.negSucc 81630245, Int.negSucc 57390612, Int.ofNat 52123009, Int.ofNat 21096072, Int.negSucc 35194875,
    Int.ofNat 1173368, Int.ofNat 18444462, Int.negSucc 9543446, Int.negSucc 3601290, Int.ofNat 5925398, Int.negSucc 2159869, Int.negSucc 509239, Int.ofNat 987402,
    Int.negSucc 574134, Int.ofNat 140603, Int.ofNat 35326, Int.negSucc 49722, Int.ofNat 28005, Int.negSucc 10298, Int.ofNat 2534, Int.negSucc 334,
    Int.negSucc 76, Int.ofNat 68, Int.negSucc 26, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5811619294352215, Int.negSucc 7657729022893088, Int.negSucc 1425900947530064, Int.ofNat 9534895266629004, Int.negSucc 12112197893544405, Int.ofNat 9081220870720369, Int.negSucc 3801616622066280, Int.negSucc 225816437929848,
    Int.ofNat 1683566847815447, Int.negSucc 1334668407784159, Int.ofNat 524381328055141, Int.negSucc 23787993286959, Int.negSucc 102377973000993, Int.ofNat 67813015775554, Int.negSucc 25028704432392, Int.ofNat 7799416917537,
    Int.negSucc 3069207493765, Int.ofNat 962343440246, Int.ofNat 77003376021, Int.negSucc 180839114166, Int.ofNat 10170628283, Int.ofNat 45433251799, Int.negSucc 12366247984, Int.negSucc 11925988511,
    Int.ofNat 7737816395, Int.ofNat 2575584643, Int.negSucc 4001659537, Int.negSucc 95786744, Int.ofNat 1664512653, Int.negSucc 164033067, Int.negSucc 765218182, Int.ofNat 89640069,
    Int.ofNat 643380226, Int.negSucc 156220539, Int.negSucc 587115242, Int.ofNat 227094800, Int.ofNat 410811273, Int.negSucc 212083191, Int.negSucc 221960575, Int.ofNat 147576074,
    Int.ofNat 98895945, Int.negSucc 83710902, Int.negSucc 38335220, Int.ofNat 40205257, Int.ofNat 13123615, Int.negSucc 16083268, Int.negSucc 4094209, Int.ofNat 4806182,
    Int.ofNat 1675638, Int.negSucc 862984, Int.negSucc 1108307, Int.ofNat 234553, Int.ofNat 479232, Int.negSucc 226815, Int.ofNat 43147, Int.ofNat 37310,
    Int.negSucc 87318, Int.ofNat 46423, Int.negSucc 6078, Int.negSucc 5411, Int.ofNat 7196, Int.negSucc 4452, Int.ofNat 1946, Int.negSucc 732,
    Int.ofNat 223, Int.negSucc 57, Int.ofNat 13, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p1 : List (List Int) := [
  [
    Int.ofNat 5522141064719188, Int.negSucc 13304479359445334, Int.ofNat 17198303986691509, Int.negSucc 17271025372541079, Int.ofNat 11404953050810279, Int.negSucc 2855793499588920, Int.negSucc 3262421959899698, Int.ofNat 4604189469588109,
    Int.negSucc 2660197745441228, Int.ofNat 299660723148970, Int.ofNat 839673151006243, Int.negSucc 840451981555840, Int.ofNat 456222276905735, Int.negSucc 171532154198028, Int.ofNat 54590993293650, Int.negSucc 18508711375653,
    Int.ofNat 4928907642258, Int.ofNat 432965729932, Int.negSucc 813844146443, Int.negSucc 41877884593, Int.ofNat 232865619286, Int.negSucc 17235391160, Int.negSucc 76459761558, Int.ofNat 19446970198,
    Int.ofNat 27742703048, Int.negSucc 13863140453, Int.negSucc 10521857991, Int.ofNat 8804042147, Int.ofNat 3753878578, Int.negSucc 5332912067, Int.negSucc 1490791356, Int.ofNat 3378901603,
    Int.ofNat 1082404102, Int.negSucc 2297456519, Int.negSucc 1009643256, Int.ofNat 1539120541, Int.ofNat 793669835, Int.negSucc 944646175, Int.negSucc 508764809, Int.ofNat 523463450,
    Int.ofNat 283108000, Int.negSucc 268481615, Int.negSucc 146396744, Int.ofNat 135969915, Int.ofNat 71620798, Int.negSucc 74626569, Int.negSucc 28165708, Int.ofNat 43966464,
    Int.ofNat 1420023, Int.negSucc 21137343, Int.ofNat 9124452, Int.ofNat 3649707, Int.negSucc 5843858, Int.ofNat 2589470, Int.ofNat 342756, Int.negSucc 1094161,
    Int.ofNat 638697, Int.negSucc 173715, Int.negSucc 22251, Int.ofNat 54640, Int.negSucc 32918, Int.ofNat 13224, Int.negSucc 3983, Int.ofNat 820,
    Int.negSucc 75, Int.negSucc 26, Int.ofNat 19, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4971924311970003, Int.ofNat 8565546687804926, Int.negSucc 4715149950402699, Int.negSucc 473208614368688, Int.ofNat 4920361518794172, Int.negSucc 6636741438462074, Int.ofNat 5224357265414820, Int.negSucc 2186385943210330,
    Int.negSucc 397753543680216, Int.ofNat 1448164330555493, Int.negSucc 1249375112533757, Int.ofNat 653969079532271, Int.negSucc 229330279567754, Int.ofNat 60936878606282, Int.negSucc 19919498103321, Int.ofNat 7907575495454,
    Int.negSucc 443138366246, Int.negSucc 1663001247626, Int.ofNat 532872872756, Int.ofNat 323605790502, Int.negSucc 213904551722, Int.negSucc 57592291286, Int.ofNat 85737096741, Int.ofNat 1518964004,
    Int.negSucc 35429056920, Int.ofNat 7232511651, Int.ofNat 15259291135, Int.negSucc 6741354294, Int.negSucc 6835502621, Int.ofNat 5382313357, Int.ofNat 3084931574, Int.negSucc 3911993690,
    Int.negSucc 1474097474, Int.ofNat 2425671860, Int.ofNat 887239369, Int.negSucc 1291070932, Int.negSucc 652053149, Int.ofNat 627924011, Int.ofNat 464599157, Int.negSucc 301899568,
    Int.negSucc 286127886, Int.ofNat 152827901, Int.ofNat 151335892, Int.negSucc 85363113, Int.negSucc 68906665, Int.ofNat 53600871, Int.ofNat 22972567, Int.negSucc 34245370,
    Int.ofNat 1344442, Int.ofNat 16665288, Int.negSucc 9017315, Int.negSucc 2790210, Int.ofNat 5223376, Int.negSucc 1962942, Int.negSucc 422025, Int.ofNat 808015,
    Int.negSucc 450540, Int.ofNat 105850, Int.ofNat 29191, Int.negSucc 35878, Int.ofNat 17725, Int.negSucc 5301, Int.ofNat 604, Int.ofNat 294,
    Int.negSucc 242, Int.ofNat 106, Int.negSucc 33, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2041354106736268, Int.ofNat 6491423212988302, Int.negSucc 11301480684258751, Int.ofNat 13662819102313550, Int.negSucc 10925732462300832, Int.ofNat 4773803959186395, Int.ofNat 842622616409975, Int.negSucc 3285680059207751,
    Int.ofNat 2775035291719195, Int.negSucc 1177062423813080, Int.ofNat 21877435953598, Int.ofNat 328894511715502, Int.negSucc 240574463442960, Int.ofNat 97580868275144, Int.negSucc 29495132836295, Int.ofNat 11116327230817,
    Int.negSucc 4916294762590, Int.ofNat 826454286841, Int.ofNat 588458323876, Int.negSucc 279513739268, Int.negSucc 89867954507, Int.ofNat 90177657050, Int.ofNat 6483159629, Int.negSucc 29979833163,
    Int.ofNat 5346797904, Int.ofNat 9924063000, Int.negSucc 4507569350, Int.negSucc 3339508408, Int.ofNat 2618867741, Int.ofNat 1338122412, Int.negSucc 1657220577, Int.negSucc 488698637,
    Int.ofNat 1192624863, Int.negSucc 29281564, Int.negSucc 783986627, Int.ofNat 236738775, Int.ofNat 416880293, Int.negSucc 227211220, Int.negSucc 174741644, Int.ofNat 149647419,
    Int.ofNat 56253194, Int.negSucc 81751959, Int.negSucc 10993135, Int.ofNat 38465003, Int.negSucc 2444759, Int.negSucc 14037370, Int.ofNat 3903731, Int.ofNat 1807352,
    Int.negSucc 942992, Int.ofNat 1866523, Int.negSucc 1861570, Int.negSucc 589513, Int.ofNat 1680109, Int.negSucc 732306, Int.negSucc 140969, Int.ofNat 342563,
    Int.negSucc 251522, Int.ofNat 90349, Int.ofNat 5902, Int.negSucc 26196, Int.ofNat 19932, Int.negSucc 10162, Int.ofNat 3951, Int.negSucc 1287,
    Int.ofNat 350, Int.negSucc 78, Int.ofNat 15, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3499563830826325, Int.negSucc 7712704205587948, Int.ofNat 8354706214399697, Int.negSucc 6387546230827450, Int.ofNat 1617229596995891, Int.ofNat 3205071959166167, Int.negSucc 5141617306725245, Int.ofNat 3788898177803125,
    Int.negSucc 1117351732173804, Int.negSucc 763048522867782, Int.ofNat 1211399217571590, Int.negSucc 826980753418305, Int.ofNat 364621831805359, Int.negSucc 121962343847909, Int.ofNat 42831600946963, Int.negSucc 17411803482666,
    Int.ofNat 3727655821757, Int.ofNat 1600896353755, Int.negSucc 1092867461134, Int.negSucc 194545243635, Int.ofNat 332150380071, Int.negSucc 8970318800, Int.negSucc 103095483247, Int.ofNat 25569756922,
    Int.ofNat 33904855788, Int.negSucc 18293137354, Int.negSucc 11253148099, Int.ofNat 10804229332, Int.ofNat 3523913338, Int.negSucc 6114616372, Int.negSucc 1252877854, Int.ofNat 3819736425,
    Int.ofNat 773358523, Int.negSucc 2634434761, Int.negSucc 624490074, Int.ofNat 1749133661, Int.ofNat 452687610, Int.negSucc 1031233798, Int.negSucc 282572026, Int.ofNat 539921947,
    Int.ofNat 161786287, Int.negSucc 262055293, Int.negSucc 90747262, Int.ofNat 127605221, Int.ofNat 49326771, Int.negSucc 68952319, Int.negSucc 21100087, Int.ofNat 41139610,
    Int.ofNat 484079, Int.negSucc 20677455, Int.ofNat 8777318, Int.ofNat 4154326, Int.negSucc 5886059, Int.ofNat 2363393, Int.ofNat 471046, Int.negSucc 1139323,
    Int.ofNat 648650, Int.negSucc 159544, Int.negSucc 35731, Int.ofNat 61087, Int.negSucc 35705, Int.ofNat 14021, Int.negSucc 4119, Int.ofNat 831,
    Int.negSucc 64, Int.negSucc 32, Int.ofNat 20, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 832358350244, Int.negSucc 1181958160982493, Int.ofNat 3939237792284790, Int.negSucc 6419028839284572, Int.ofNat 6916750500472320, Int.negSucc 5045080896795381, Int.ofNat 1944444054956092, Int.ofNat 671620900168535,
    Int.negSucc 1789111397003428, Int.ofNat 1578858009526415, Int.negSucc 863449581013705, Int.ofNat 304420883209821, Int.negSucc 67565687608085, Int.ofNat 16984538611683, Int.negSucc 10297579487830, Int.ofNat 2117288153106,
    Int.ofNat 3036916846255, Int.negSucc 2173208897063, Int.negSucc 792532860, Int.ofNat 566497466104, Int.negSucc 163251916844, Int.negSucc 115764450866, Int.ofNat 85924315831, Int.ofNat 13893262395,
    Int.negSucc 37456105144, Int.ofNat 4658274101, Int.ofNat 15985329534, Int.negSucc 6284795844, Int.negSucc 6607732399, Int.ofNat 5109892740, Int.ofNat 2546491850, Int.negSucc 3446837146,
    Int.negSucc 1114500310, Int.ofNat 1963829135, Int.ofNat 765390922, Int.negSucc 1001633260, Int.negSucc 631458315, Int.ofNat 500376006, Int.ofNat 455948182, Int.negSucc 257589454,
    Int.negSucc 271585133, Int.ofNat 135532736, Int.ofNat 136046835, Int.negSucc 72639003, Int.negSucc 57783550, Int.ofNat 40718694, Int.ofNat 18338237, Int.negSucc 23165375,
    Int.negSucc 45121, Int.ofNat 10663121, Int.negSucc 5502800, Int.negSucc 1864649, Int.ofNat 3427697, Int.negSucc 1199643, Int.negSucc 411625, Int.ofNat 560067,
    Int.negSucc 260709, Int.ofNat 40118, Int.ofNat 32132, Int.negSucc 25205, Int.ofNat 9132, Int.negSucc 1267, Int.negSucc 793, Int.ofNat 688,
    Int.negSucc 322, Int.ofNat 116, Int.negSucc 33, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1952880048925363, Int.ofNat 5339738953177862, Int.negSucc 7876828794997402, Int.ofNat 8177524503369759, Int.negSucc 4935333606371610, Int.ofNat 127012782429738, Int.ofNat 3144914076082430, Int.negSucc 3504240969537380,
    Int.ofNat 1948602953514714, Int.negSucc 292623628010921, Int.negSucc 477001635227978, Int.ofNat 482688511179254, Int.negSucc 249227030139780, Int.ofNat 90064236970556, Int.negSucc 33477144202881, Int.ofNat 15950789410110,
    Int.negSucc 5138712345451, Int.negSucc 691480323510, Int.ofNat 1252407118882, Int.negSucc 153577574203, Int.negSucc 268627590797, Int.ofNat 108212913026, Int.ofNat 41849530400, Int.negSucc 41925942372,
    Int.negSucc 1614898854, Int.ofNat 14612459396, Int.negSucc 2692458605, Int.negSucc 5388635354, Int.ofNat 2132133914, Int.ofNat 2267331121, Int.negSucc 1428053028, Int.negSucc 846650990,
    Int.ofNat 736296953, Int.ofNat 129397352, Int.negSucc 172108606, Int.ofNat 101995382, Int.negSucc 113543599, Int.negSucc 98402710, Int.ofNat 171668331, Int.ofNat 50785262,
    Int.negSucc 133318946, Int.negSucc 19966539, Int.ofNat 83188865, Int.ofNat 3393249, Int.negSucc 46761926, Int.ofNat 7101672, Int.ofNat 22106229, Int.negSucc 11858673,
    Int.negSucc 4738416, Int.ofNat 8802321, Int.negSucc 3900923, Int.negSucc 1851973, Int.ofNat 3378417, Int.negSucc 1490594, Int.negSucc 258833, Int.ofNat 656384,
    Int.negSucc 420493, Int.ofNat 136700, Int.ofNat 10370, Int.negSucc 39609, Int.ofNat 27706, Int.negSucc 13191, Int.ofNat 4832, Int.negSucc 1445,
    Int.ofNat 357, Int.negSucc 69, Int.ofNat 10, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 827027393715089, Int.negSucc 1866653132552472, Int.ofNat 1812910467633708, Int.negSucc 461316816191122, Int.negSucc 1879321313397253, Int.ofNat 3562666349850835, Int.negSucc 3319566861740229, Int.ofNat 1531714901719591,
    Int.ofNat 333168742958080, Int.negSucc 1200731479763282, Int.ofNat 1085661075698049, Int.negSucc 609620777464691, Int.ofNat 248336940712957, Int.negSucc 90009117424449, Int.ofNat 36323461044949, Int.negSucc 11770882882112,
    Int.negSucc 700997664700, Int.ofNat 2721583803636, Int.negSucc 548181895387, Int.negSucc 615738778750, Int.ofNat 340483352027, Int.ofNat 76001170035, Int.negSucc 126394072476, Int.ofNat 13225058147,
    Int.ofNat 41505768946, Int.negSucc 16358629155, Int.negSucc 13523384495, Int.ofNat 10029530530, Int.ofNat 4768192745, Int.negSucc 5846311463, Int.negSucc 2089865908, Int.ofNat 3817785983,
    Int.ofNat 1110825607, Int.negSucc 2569821792, Int.negSucc 639759570, Int.ofNat 1559355552, Int.ofNat 394194567, Int.negSucc 821875871, Int.negSucc 254014417, Int.ofNat 390708545,
    Int.ofNat 161682686, Int.negSucc 182121106, Int.negSucc 98936031, Int.ofNat 93728642, Int.ofNat 56474961, Int.negSucc 58369776, Int.negSucc 25230604, Int.ofNat 39994133,
    Int.ofNat 1794121, Int.negSucc 21778770, Int.ofNat 8954495, Int.ofNat 4829488, Int.negSucc 6199033, Int.ofNat 2191185, Int.ofNat 588354, Int.negSucc 1125351,
    Int.ofNat 617835, Int.negSucc 139552, Int.negSucc 40853, Int.ofNat 57335, Int.negSucc 31726, Int.ofNat 11695, Int.negSucc 3077, Int.ofNat 475,
    Int.ofNat 38, Int.negSucc 57, Int.ofNat 25, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 664341167559588, Int.negSucc 2363936796189414, Int.ofNat 4495029276842580, Int.negSucc 5697064072538763, Int.ofNat 4712458426116430, Int.negSucc 2058254981472308, Int.negSucc 604762401299879, Int.ofNat 1944251563645860,
    Int.negSucc 1832654086795351, Int.ofNat 1036355588431334, Int.negSucc 340164591584943, Int.ofNat 25801123117682, Int.ofNat 29158341667048, Int.negSucc 13788740933828, Int.ofNat 7341913148708, Int.negSucc 7773753799679,
    Int.ofNat 4651593272180, Int.negSucc 414817801060, Int.negSucc 1043767903716, Int.ofNat 477153212008, Int.ofNat 115735897484, Int.negSucc 175789500604, Int.ofNat 35403748076, Int.ofNat 41833979844,
    Int.negSucc 29980663252, Int.negSucc 5298282305, Int.ofNat 14786820359, Int.negSucc 2096505339, Int.negSucc 6244662500, Int.ofNat 2591517775, Int.ofNat 2615115454, Int.negSucc 1734522750,
    Int.negSucc 1522382348, Int.ofNat 978898063, Int.ofNat 1201855616, Int.negSucc 556805845, Int.negSucc 904162050, Int.ofNat 337040533, Int.ofNat 573836807, Int.negSucc 202866361,
    Int.negSucc 310137681, Int.ofNat 113878184, Int.ofNat 147273031, Int.negSucc 59789371, Int.negSucc 62679164, Int.ofNat 31227932, Int.ofNat 22691769, Int.negSucc 16754418,
    Int.negSucc 4519071, Int.ofNat 7682947, Int.negSucc 1888822, Int.negSucc 1712311, Int.ofNat 1782848, Int.negSucc 422223, Int.negSucc 352154, Int.ofNat 277570,
    Int.negSucc 60570, Int.negSucc 22079, Int.ofNat 24211, Int.negSucc 6262, Int.negSucc 3303, Int.ofNat 4196, Int.negSucc 2567, Int.ofNat 1138,
    Int.negSucc 402, Int.ofNat 120, Int.negSucc 30, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p2 : List (List Int) := [
  [
    Int.negSucc 775615637648412, Int.ofNat 2671221939767641, Int.negSucc 4576827503363706, Int.ofNat 4614865113308501, Int.negSucc 1985396396414252, Int.negSucc 1439148445245899, Int.ofNat 3205805430190310, Int.negSucc 2619717667595979,
    Int.ofNat 900085670771663, Int.ofNat 421099093325647, Int.negSucc 790294142475482, Int.ofNat 568322251534621, Int.negSucc 269371400917826, Int.ofNat 104332491725240, Int.negSucc 41836194964046, Int.ofNat 15110964359688,
    Int.negSucc 1209222050520, Int.negSucc 2441320279471, Int.ofNat 883495180784, Int.ofNat 463664286601, Int.negSucc 400512460613, Int.negSucc 4479239209, Int.ofNat 118110851174, Int.negSucc 37664411674,
    Int.negSucc 27265559696, Int.ofNat 21773868823, Int.ofNat 5238509861, Int.negSucc 10458404896, Int.negSucc 256385712, Int.ofNat 5066384865, Int.negSucc 520814633, Int.negSucc 2601705664,
    Int.ofNat 64636369, Int.ofNat 1519231275, Int.ofNat 380940550, Int.negSucc 986066990, Int.negSucc 466237904, Int.ofNat 627824472, Int.ofNat 345769462, Int.negSucc 359707217,
    Int.negSucc 205197798, Int.ofNat 184121719, Int.ofNat 110427873, Int.negSucc 90387302, Int.negSucc 55932889, Int.ofNat 48637766, Int.ofNat 23132624, Int.negSucc 29379415,
    Int.negSucc 2264557, Int.ofNat 14846365, Int.negSucc 6721666, Int.negSucc 2629028, Int.ofNat 4761810, Int.negSucc 2138192, Int.negSucc 352280, Int.ofNat 946869,
    Int.negSucc 569573, Int.ofNat 161885, Int.ofNat 25285, Int.negSucc 55580, Int.ofNat 35249, Int.negSucc 15350, Int.ofNat 5126, Int.negSucc 1341,
    Int.ofNat 266, Int.negSucc 30, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 84335068133132, Int.negSucc 339679395079946, Int.ofNat 363827687213047, Int.ofNat 453425077686554, Int.negSucc 1813866696751529, Int.ofNat 2536068489039402, Int.negSucc 1869065247096682, Int.ofNat 310336963684441,
    Int.ofNat 996014240084888, Int.negSucc 1388664084248144, Int.ofNat 1061494737612131, Int.negSucc 563084360635465, Int.ofNat 229418759424942, Int.negSucc 81863862913149, Int.ofNat 26598195721677, Int.negSucc 4054519423084,
    Int.negSucc 2756639965519, Int.ofNat 1490794743685, Int.ofNat 557594562290, Int.negSucc 720042763642, Int.ofNat 87557702259, Int.ofNat 206241137856, Int.negSucc 115410786046, Int.negSucc 29219461114,
    Int.ofNat 58249657037, Int.negSucc 7961628679, Int.negSucc 24097191906, Int.ofNat 10103733489, Int.ofNat 9857681675, Int.negSucc 7655733413, Int.negSucc 4211257198, Int.ofNat 5362538074,
    Int.ofNat 1932830864, Int.negSucc 3356994301, Int.negSucc 1078819628, Int.ofNat 1832884981, Int.ofNat 736549130, Int.negSucc 903590328, Int.negSucc 504783307, Int.ofNat 430007865,
    Int.ofNat 306441240, Int.negSucc 212125451, Int.negSucc 162378483, Int.ofNat 115179434, Int.ofNat 74933050, Int.negSucc 70329487, Int.negSucc 25489522, Int.ofNat 44063004,
    Int.negSucc 1470999, Int.negSucc 21748212, Int.ofNat 10515557, Int.ofNat 4286217, Int.negSucc 6413140, Int.ofNat 2221550, Int.ofNat 647156, Int.negSucc 1092481,
    Int.ofNat 562885, Int.negSucc 106598, Int.negSucc 50577, Int.ofNat 53061, Int.negSucc 25183, Int.ofNat 7389, Int.negSucc 987, Int.negSucc 326,
    Int.ofNat 294, Int.negSucc 128, Int.ofNat 41, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 322667514084001, Int.negSucc 1316060139110024, Int.ofNat 2678247765572111, Int.negSucc 3385287719650490, Int.ofNat 2618537402661828, Int.negSucc 768280426978959, Int.negSucc 1006832223895655, Int.ofNat 1804545231102428,
    Int.negSucc 1580704924380999, Int.ofNat 907193219977913, Int.negSucc 340959002605707, Int.ofNat 67884745999175, Int.ofNat 6281589608962, Int.negSucc 13777557755607, Int.ofNat 11685956044164, Int.negSucc 7192418795713,
    Int.ofNat 1654093872130, Int.ofNat 1131914245965, Int.negSucc 876510502076, Int.negSucc 25102601974, Int.ofNat 281875595874, Int.negSucc 122624236946, Int.negSucc 31004807646, Int.ofNat 64025162959,
    Int.negSucc 21615131870, Int.negSucc 19688034781, Int.ofNat 18776262355, Int.ofNat 3146701222, Int.negSucc 10255673536, Int.ofNat 1133524563, Int.ofNat 5427285161, Int.negSucc 1907040484,
    Int.negSucc 3299874496, Int.ofNat 1807353239, Int.ofNat 2138765667, Int.negSucc 1389354744, Int.negSucc 1296562357, Int.ofNat 905679002, Int.ofNat 700023526, Int.negSucc 520577887,
    Int.negSucc 336086192, Int.ofNat 274258757, Int.ofNat 143343430, Int.negSucc 136506659, Int.negSucc 51611808, Int.ofNat 64585665, Int.ofNat 11833064, Int.negSucc 27114296,
    Int.ofNat 1884611, Int.ofNat 8079239, Int.negSucc 3065894, Int.negSucc 821272, Int.ofNat 995845, Int.negSucc 212577, Int.negSucc 146205, Int.ofNat 41407,
    Int.ofNat 81977, Int.negSucc 68581, Int.ofNat 16201, Int.ofNat 13192, Int.negSucc 17495, Int.ofNat 11514, Int.negSucc 5532, Int.ofNat 2144,
    Int.negSucc 696, Int.ofNat 194, Int.negSucc 47, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 200089081027226, Int.ofNat 931280733218756, Int.negSucc 1817551833929565, Int.ofNat 1784338637490548, Int.negSucc 487369752424618, Int.negSucc 1117801290138860, Int.ofNat 1842563264590615, Int.negSucc 1408574507864338,
    Int.ofNat 471265422986962, Int.ofNat 209896792058825, Int.negSucc 394334811225732, Int.ofNat 286752430516395, Int.negSucc 143155599483284, Int.ofNat 60425303269927, Int.negSucc 23493114580458, Int.ofNat 5779205462406,
    Int.ofNat 1278788703079, Int.negSucc 1438066504186, Int.negSucc 124570702769, Int.ofNat 559042287813, Int.negSucc 180889468535, Int.negSucc 104593513638, Int.ofNat 110043821032, Int.negSucc 16975391533,
    Int.negSucc 36241952393, Int.ofNat 24672770287, Int.ofNat 6452945919, Int.negSucc 13721218699, Int.ofNat 1284638031, Int.ofNat 5927057580, Int.negSucc 1956966090, Int.negSucc 2590090610,
    Int.ofNat 1305376386, Int.ofNat 1450992990, Int.negSucc 806286128, Int.negSucc 911229555, Int.ofNat 508944786, Int.ofNat 504471107, Int.negSucc 291717471, Int.negSucc 225030444,
    Int.ofNat 131364090, Int.ofNat 79897987, Int.negSucc 35087497, Int.negSucc 25292771, Int.negSucc 7411860, Int.ofNat 13866500, Int.ofNat 15874867, Int.negSucc 15382194,
    Int.negSucc 7064748, Int.ofNat 12944003, Int.negSucc 3196153, Int.negSucc 4228599, Int.ofNat 4417702, Int.negSucc 1515977, Int.negSucc 642237, Int.ofNat 1052039,
    Int.negSucc 591252, Int.ofNat 147793, Int.ofNat 44416, Int.negSucc 71322, Int.ofNat 45307, Int.negSucc 20494, Int.ofNat 7373, Int.negSucc 2187,
    Int.ofNat 543, Int.negSucc 112, Int.ofNat 18, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 88935064033502, Int.ofNat 503911767097400, Int.negSucc 1233235443824473, Int.ofNat 1799049980586693, Int.negSucc 1734578475900894, Int.ofNat 1022337644931522, Int.negSucc 86511711641484, Int.negSucc 565957600399871,
    Int.ofNat 722148799200468, Int.negSucc 529509867106531, Int.ofNat 265360237888502, Int.negSucc 95598769951761, Int.ofNat 27870789189825, Int.negSucc 7452981699915, Int.negSucc 547627565066, Int.ofNat 3177495593204,
    Int.negSucc 1656210708153, Int.negSucc 363491063358, Int.ofNat 734188113243, Int.negSucc 185289872191, Int.negSucc 167530230041, Int.ofNat 151434087634, Int.negSucc 24310222333, Int.negSucc 48415357758,
    Int.ofNat 39323135304, Int.ofNat 3520245490, Int.negSucc 21105710618, Int.ofNat 6407720592, Int.ofNat 8152366681, Int.negSucc 5895535329, Int.negSucc 2338431904, Int.ofNat 3567203080,
    Int.ofNat 536520788, Int.negSucc 1731306055, Int.negSucc 275265931, Int.ofNat 734145908, Int.ofNat 292216077, Int.negSucc 291265424, Int.negSucc 245878956, Int.ofNat 108355702,
    Int.ofNat 159934721, Int.negSucc 35515939, Int.negSucc 89373957, Int.ofNat 10967306, Int.ofNat 47477365, Int.negSucc 7434457, Int.negSucc 24604553, Int.ofNat 10714889,
    Int.ofNat 8875460, Int.negSucc 10583293, Int.ofNat 1791988, Int.ofNat 4393852, Int.negSucc 3816111, Int.ofNat 697478, Int.ofNat 918915, Int.negSucc 876851,
    Int.ofNat 371126, Int.negSucc 34674, Int.negSucc 66473, Int.ofNat 56553, Int.negSucc 28272, Int.ofNat 10432, Int.negSucc 2976, Int.ofNat 646,
    Int.negSucc 90, Int.negSucc 0, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 250724210565593, Int.negSucc 1362655798423675, Int.ofNat 2918119918859877, Int.negSucc 3260671403351373, Int.ofNat 1721989000438839, Int.ofNat 511852400627429, Int.negSucc 1778945404513735, Int.ofNat 1535731264682252,
    Int.negSucc 516036398749337, Int.negSucc 296659064055295, Int.ofNat 525392381808181, Int.negSucc 381433857688935, Int.ofNat 185225432303102, Int.negSucc 72441955005709, Int.ofNat 27043934452294, Int.negSucc 8237928242241,
    Int.ofNat 26711970850, Int.ofNat 1414928384681, Int.negSucc 217010713449, Int.negSucc 455200581057, Int.ofNat 260191857040, Int.ofNat 40146166409, Int.negSucc 110796641823, Int.ofNat 42221837896,
    Int.ofNat 22755205706, Int.negSucc 28424009854, Int.ofNat 2001354233, Int.ofNat 11524946103, Int.negSucc 4523993480, Int.negSucc 3766611941, Int.ofNat 2848370234, Int.ofNat 879287692,
    Int.negSucc 1071370131, Int.negSucc 6967271, Int.negSucc 14173722, Int.negSucc 83736525, Int.ofNat 388072124, Int.negSucc 4227306, Int.negSucc 361313142, Int.ofNat 52241161,
    Int.ofNat 226887578, Int.negSucc 51304816, Int.negSucc 117831427, Int.ofNat 38333003, Int.ofNat 53134511, Int.negSucc 28900056, Int.negSucc 16614322, Int.ofNat 19551848,
    Int.negSucc 2206987, Int.negSucc 7843650, Int.ofNat 6224957, Int.negSucc 408916, Int.negSucc 2408616, Int.ofNat 1677603, Int.negSucc 313030, Int.negSucc 273976,
    Int.ofNat 278049, Int.negSucc 127302, Int.ofNat 26824, Int.ofNat 5958, Int.negSucc 8197, Int.ofNat 4155, Int.negSucc 1381, Int.ofNat 307,
    Int.negSucc 26, Int.negSucc 13, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 248909082428105, Int.ofNat 912806684021850, Int.negSucc 1480837329538505, Int.ofNat 1089798900202794, Int.ofNat 289845823064248, Int.negSucc 1482641709334698, Int.ofNat 1455329099145544, Int.negSucc 378467091116893,
    Int.negSucc 747318517954644, Int.ofNat 1185152534042917, Int.negSucc 967838093330244, Int.ofNat 539744726427319, Int.negSucc 225612171298471, Int.ofNat 77866535097852, Int.negSucc 23690110643263, Int.ofNat 4517086780441,
    Int.ofNat 956466961291, Int.negSucc 579956621478, Int.negSucc 481918616879, Int.ofNat 451205406282, Int.ofNat 13662777358, Int.negSucc 204940502465, Int.ofNat 100687125289, Int.ofNat 43472864080,
    Int.negSucc 69297687725, Int.ofNat 9158531096, Int.ofNat 29359969600, Int.negSucc 13699497395, Int.negSucc 10198150805, Int.ofNat 9135142282, Int.ofNat 3532611737, Int.negSucc 5492120254,
    Int.negSucc 1385925737, Int.ofNat 3091487915, Int.ofNat 716027693, Int.negSucc 1539021672, Int.negSucc 509422580, Int.ofNat 684691074, Int.ofNat 384954962, Int.negSucc 299241234,
    Int.negSucc 260369977, Int.ofNat 147326483, Int.ofNat 156466420, Int.negSucc 90167473, Int.negSucc 83846071, Int.ofNat 66487517, Int.ofNat 33378763, Int.negSucc 47668900,
    Int.negSucc 410068, Int.ofNat 23865181, Int.negSucc 11094353, Int.negSucc 3927801, Int.ofNat 6260274, Int.negSucc 2483245, Int.negSucc 341496, Int.ofNat 922474,
    Int.negSucc 513606, Int.ofNat 126571, Int.ofNat 18047, Int.negSucc 30755, Int.ofNat 13912, Int.negSucc 2886, Int.negSucc 505, Int.ofNat 751,
    Int.negSucc 395, Int.ofNat 148, Int.negSucc 45, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 124205107699318, Int.ofNat 374364380657396, Int.negSucc 1703587812927438, Int.ofNat 2585192515939064, Int.negSucc 2226717291767246, Int.ofNat 819905518504132, Int.ofNat 711573155381974, Int.negSucc 1528426084958030,
    Int.ofNat 1462535237099741, Int.negSucc 924394705831908, Int.ofNat 402648422145761, Int.negSucc 112156225497507, Int.ofNat 11490733849444, Int.ofNat 7958328927052, Int.negSucc 7744628702543, Int.ofNat 4157415562750,
    Int.negSucc 637894873955, Int.negSucc 769613416816, Int.ofNat 399640654199, Int.ofNat 163987958980, Int.negSucc 248325194751, Int.ofNat 75602546965, Int.ofNat 66658888394, Int.negSucc 82184913875,
    Int.ofNat 14654697797, Int.ofNat 35804239220, Int.negSucc 24215969412, Int.negSucc 7951324442, Int.ofNat 14441883523, Int.negSucc 724884704, Int.negSucc 7060443539, Int.ofNat 1988617594,
    Int.ofNat 3845105974, Int.negSucc 1641065496, Int.negSucc 2394998675, Int.ofNat 1126668640, Int.ofNat 1470093788, Int.negSucc 685037412, Int.negSucc 822878576, Int.ofNat 371427139,
    Int.ofNat 420001881, Int.negSucc 184313040, Int.negSucc 201255603, Int.ofNat 90333081, Int.ofNat 91542143, Int.negSucc 49593672, Int.negSucc 34807321, Int.ofNat 28971972,
    Int.ofNat 5522221, Int.negSucc 12487174, Int.ofNat 3583325, Int.ofNat 1917926, Int.negSucc 1903132, Int.ofNat 477235, Int.ofNat 116675, Int.negSucc 38909,
    Int.negSucc 67346, Int.ofNat 47729, Int.ofNat 4367, Int.negSucc 28425, Int.ofNat 25935, Int.negSucc 15330, Int.ofNat 6986, Int.negSucc 2614,
    Int.ofNat 829, Int.negSucc 227, Int.ofNat 54, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p3 : List (List Int) := [
  [
    Int.ofNat 87519922192832, Int.negSucc 1426490915280108, Int.ofNat 3715389915011379, Int.negSucc 4321648615004878, Int.ofNat 2281049017007120, Int.ofNat 747844141253871, Int.negSucc 2442495616982750, Int.ofNat 2058885235616144,
    Int.negSucc 632075585498354, Int.negSucc 478476260227276, Int.ofNat 771469526554735, Int.negSucc 554198871171968, Int.ofNat 270749655116171, Int.negSucc 105684817280562, Int.ofNat 37348783475425, Int.negSucc 10228273305359,
    Int.ofNat 73537644403, Int.ofNat 1179729473951, Int.ofNat 157888554003, Int.negSucc 569743813033, Int.ofNat 126482910035, Int.ofNat 199181292982, Int.negSucc 152374760472, Int.negSucc 17733071261,
    Int.ofNat 82945364045, Int.negSucc 29546476693, Int.negSucc 27890091208, Int.ofNat 24135080629, Int.ofNat 5030271049, Int.negSucc 12447184548, Int.ofNat 365929069, Int.ofNat 6118148655,
    Int.negSucc 501874124, Int.negSucc 3557014768, Int.ofNat 66103404, Int.ofNat 2254458994, Int.ofNat 98682969, Int.negSucc 1331993102, Int.negSucc 111805282, Int.ofNat 699241323,
    Int.ofNat 89911445, Int.negSucc 334789283, Int.negSucc 63201174, Int.ofNat 155329663, Int.ofNat 37510948, Int.negSucc 74928839, Int.negSucc 16704472, Int.ofNat 39745393,
    Int.ofNat 851118, Int.negSucc 20567978, Int.ofNat 8424971, Int.ofNat 5346001, Int.negSucc 7123025, Int.ofNat 2467323, Int.ofNat 1063612, Int.negSucc 1644175,
    Int.ofNat 877109, Int.negSucc 181996, Int.negSucc 94072, Int.ofNat 115520, Int.negSucc 67533, Int.ofNat 28508, Int.negSucc 9500, Int.ofNat 2562,
    Int.negSucc 552, Int.ofNat 88, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 284047674585420, Int.ofNat 1444272680060753, Int.negSucc 2829188829415824, Int.ofNat 2596210740828475, Int.negSucc 442248358865386, Int.negSucc 1742171199372150, Int.ofNat 2087491508522366, Int.negSucc 644143787222935,
    Int.negSucc 1065872366091698, Int.ofNat 1801833050684271, Int.negSucc 1515455514446768, Int.ofNat 862785992952820, Int.negSucc 364484954965471, Int.ofNat 124933815361597, Int.negSucc 38072834368120, Int.ofNat 8728271838447,
    Int.ofNat 125449827496, Int.negSucc 654004701394, Int.negSucc 356676441487, Int.ofNat 353532819975, Int.ofNat 111801903878, Int.negSucc 238467246055, Int.ofNat 38719531735, Int.ofNat 121287782639,
    Int.negSucc 78741081943, Int.negSucc 35173436535, Int.ofNat 58141060286, Int.negSucc 2817703658, Int.negSucc 29898044933, Int.ofNat 11571722004, Int.ofNat 13079331735, Int.negSucc 9732861792,
    Int.negSucc 6272896021, Int.ofNat 6121322658, Int.ofNat 3920015536, Int.negSucc 3398705241, Int.negSucc 2708651459, Int.ofNat 1787793853, Int.ofNat 1714829542, Int.negSucc 922329694,
    Int.negSucc 944428721, Int.ofNat 476156351, Int.ofNat 455862392, Int.negSucc 252473333, Int.negSucc 193330745, Int.ofNat 140678697, Int.ofNat 66076188, Int.negSucc 80431386,
    Int.negSucc 7363527, Int.ofNat 40083361, Int.negSucc 14093620, Int.negSucc 10324198, Int.ofNat 11365138, Int.negSucc 2929761, Int.negSucc 2000507, Int.ofNat 2222552,
    Int.negSucc 941309, Int.ofNat 81186, Int.ofNat 157733, Int.negSucc 123096, Int.ofNat 53568, Int.negSucc 15269, Int.ofNat 2186, Int.ofNat 494,
    Int.negSucc 492, Int.ofNat 215, Int.negSucc 69, Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 318781521468486, Int.negSucc 498129126582617, Int.negSucc 35320182334343, Int.ofNat 944436050200464, Int.negSucc 1647188529288478, Int.ofNat 1396884200176004, Int.negSucc 140893142514081, Int.negSucc 1308647962013631,
    Int.ofNat 2048191117348260, Int.negSucc 1858729790413751, Int.ofNat 1182967118211935, Int.negSucc 553601521041217, Int.ofNat 193658165833955, Int.negSucc 51664720069365, Int.ofNat 10586082240230, Int.negSucc 1207354095249,
    Int.negSucc 134662753062, Int.negSucc 79449713794, Int.ofNat 87930393811, Int.ofNat 78874765775, Int.negSucc 115267474850, Int.ofNat 12019406648, Int.ofNat 84819922886, Int.negSucc 68214002101,
    Int.negSucc 20334290165, Int.ofNat 59160597103, Int.negSucc 16390380403, Int.negSucc 29120395709, Int.ofNat 22538192443, Int.ofNat 7638381324, Int.negSucc 16931526694, Int.ofNat 1454920283,
    Int.ofNat 10561972007, Int.negSucc 3195455588, Int.negSucc 6181184522, Int.ofNat 2364021283, Int.ofNat 3521135839, Int.negSucc 1344526507, Int.negSucc 1922808506, Int.ofNat 721683692,
    Int.ofNat 973872061, Int.negSucc 401344753, Int.negSucc 444729860, Int.ofNat 230548710, Int.ofNat 175603611, Int.negSucc 129139729, Int.negSucc 52616987, Int.ofNat 65074087,
    Int.ofNat 5327078, Int.negSucc 26531351, Int.ofNat 6554167, Int.ofNat 6809922, Int.negSucc 4950544, Int.ofNat 117859, Int.ofNat 1395529, Int.negSucc 728643,
    Int.ofNat 5161, Int.ofNat 183633, Int.negSucc 103076, Int.ofNat 13335, Int.ofNat 19700, Int.negSucc 18920, Int.ofNat 10454, Int.negSucc 4369,
    Int.ofNat 1496, Int.negSucc 435, Int.ofNat 110, Int.negSucc 24, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 145356638878968, Int.negSucc 609440912944870, Int.ofNat 2401303770527457, Int.negSucc 3280623123939203, Int.ofNat 2314391473257062, Int.negSucc 212396681533280, Int.negSucc 1529206945558747, Int.ofNat 2013584743205585,
    Int.negSucc 1460214938751156, Int.ofNat 641787900366418, Int.negSucc 105015325393621, Int.negSucc 79229155446621, Int.ofNat 81678789319045, Int.negSucc 45997449444618, Int.ofNat 19977693019193, Int.negSucc 5812444590935,
    Int.ofNat 63395189981, Int.ofNat 547163369893, Int.ofNat 169980241025, Int.negSucc 261993110501, Int.negSucc 40260808428, Int.ofNat 158499748683, Int.negSucc 52750379143, Int.negSucc 64246074133,
    Int.ofNat 69520307750, Int.negSucc 1013547908, Int.negSucc 41109802806, Int.ofNat 21292589182, Int.ofNat 13363654883, Int.negSucc 17966533883, Int.ofNat 373602522, Int.ofNat 10422145554,
    Int.negSucc 4398308138, Int.negSucc 5065497775, Int.ofNat 4187045175, Int.ofNat 2148913561, Int.negSucc 2805690800, Int.negSucc 762115553, Int.ofNat 1537691780, Int.ofNat 187228129,
    Int.negSucc 714506850, Int.ofNat 3081647, Int.ofNat 276323719, Int.negSucc 37021783, Int.negSucc 76771260, Int.ofNat 19021940, Int.ofNat 4743200, Int.ofNat 6277489,
    Int.ofNat 3252035, Int.negSucc 14401946, Int.ofNat 7047553, Int.ofNat 4692575, Int.negSucc 7290997, Int.ofNat 3180013, Int.ofNat 697703, Int.negSucc 1762238,
    Int.ofNat 1134938, Int.negSucc 339888, Int.negSucc 55564, Int.ofNat 133109, Int.negSucc 92949, Int.ofNat 45139, Int.negSucc 17435, Int.ofNat 5631,
    Int.negSucc 1558, Int.ofNat 374, Int.negSucc 78, Int.ofNat 14, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 98964394363614, Int.ofNat 1035186502433904, Int.negSucc 2509445432097746, Int.ofNat 2748897513312124, Int.negSucc 1220911635193967, Int.negSucc 768762560147338, Int.ofNat 1625247673917603, Int.negSucc 1036035245383488,
    Int.negSucc 84566219468051, Int.ofNat 772777656449427, Int.negSucc 803184248649195, Int.ofNat 508827612509504, Int.negSucc 234525249012158, Int.ofNat 88021246241104, Int.negSucc 29023457665282, Int.ofNat 6934146477876,
    Int.ofNat 80983644124, Int.negSucc 560982969866, Int.negSucc 185921996875, Int.ofNat 197147747896, Int.ofNat 84386868498, Int.negSucc 110148834990, Int.negSucc 35685457239, Int.ofNat 92999103857,
    Int.negSucc 17848833262, Int.negSucc 55934119477, Int.ofNat 39489045595, Int.ofNat 17023997915, Int.negSucc 31726986059, Int.ofNat 3567344132, Int.ofNat 17883242476, Int.negSucc 9167406386,
    Int.negSucc 8732161278, Int.ofNat 8209183913, Int.ofNat 4133000299, Int.negSucc 5520371936, Int.negSucc 1955333761, Int.ofNat 3080912735, Int.ofNat 929811440, Int.negSucc 1478759477,
    Int.negSucc 454726054, Int.ofNat 632599298, Int.ofNat 233883172, Int.negSucc 256420936, Int.negSucc 127458453, Int.ofNat 115185595, Int.ofNat 67694807, Int.negSucc 71033884,
    Int.negSucc 20281796, Int.ofNat 45667010, Int.negSucc 11696096, Int.negSucc 14799091, Int.ofNat 14164137, Int.negSucc 3483952, Int.negSucc 2694784, Int.ofNat 3046196,
    Int.negSucc 1400941, Int.ofNat 202974, Int.ofNat 194146, Int.negSucc 188685, Int.ofNat 100057, Int.negSucc 39076, Int.ofNat 12071, Int.negSucc 2989,
    Int.ofNat 574, Int.negSucc 72, Int.negSucc 0, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 210077158754899, Int.negSucc 581626556495401, Int.ofNat 708872038498945, Int.negSucc 283572082774551, Int.negSucc 521515166553482, Int.ofNat 926673406684352, Int.negSucc 460639185661247, Int.negSucc 506746300963139,
    Int.ofNat 1216723963436231, Int.negSucc 1284229618391749, Int.ofNat 900108402772665, Int.negSucc 457298371967288, Int.ofNat 175431164404010, Int.negSucc 53710575831468, Int.ofNat 13982738481681, Int.negSucc 2596498187252,
    Int.negSucc 118178112969, Int.ofNat 163831517749, Int.ofNat 77959876701, Int.negSucc 57472744834, Int.negSucc 10764192214, Int.negSucc 2728898314, Int.ofNat 32593020278, Int.negSucc 8842094854,
    Int.negSucc 35504339958, Int.ofNat 34056941343, Int.ofNat 9521313080, Int.negSucc 32310867565, Int.ofNat 10926216087, Int.ofNat 16010351396, Int.negSucc 15857382599, Int.negSucc 3745033472,
    Int.ofNat 13097710629, Int.negSucc 980882115, Int.negSucc 8969813122, Int.ofNat 1687024681, Int.ofNat 5471740705, Int.negSucc 1246273899, Int.negSucc 2974705584, Int.ofNat 748253366,
    Int.ofNat 1432511181, Int.negSucc 411229468, Int.negSucc 611882731, Int.ofNat 212375491, Int.ofNat 236820624, Int.negSucc 106352923, Int.negSucc 88060221, Int.ofNat 59866468,
    Int.ofNat 26951669, Int.negSucc 36746231, Int.ofNat 3014660, Int.ofNat 14415718, Int.negSucc 9242102, Int.ofNat 304244, Int.ofNat 2862708, Int.negSucc 1962880,
    Int.ofNat 535645, Int.ofNat 116277, Int.negSucc 193815, Int.ofNat 105445, Int.negSucc 34908, Int.ofNat 5937, Int.ofNat 1068, Int.negSucc 1327,
    Int.ofNat 635, Int.negSucc 220, Int.ofNat 62, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 119433756674826, Int.negSucc 209510335140520, Int.ofNat 1156845792610145, Int.negSucc 1759464319014697, Int.ofNat 1456558342132413, Int.negSucc 416205623897037, Int.negSucc 676119417283717, Int.ofNat 1224961461312028,
    Int.negSucc 1133791683265341, Int.ofNat 712869602713506, Int.negSucc 313262381054392, Int.ofNat 86385961978223, Int.negSucc 4074466289499, Int.negSucc 10887473674686, Int.ofNat 7261681866104, Int.negSucc 2355556019969,
    Int.negSucc 7803149516, Int.ofNat 255385424283, Int.ofNat 49783934302, Int.negSucc 81593658254, Int.negSucc 28064683428, Int.ofNat 41888408616, Int.ofNat 17054743255, Int.negSucc 45381000300,
    Int.ofNat 16499121886, Int.ofNat 24982500860, Int.negSucc 31509275736, Int.ofNat 3066079220, Int.ofNat 20174783128, Int.negSucc 14504930116, Int.negSucc 4431631852, Int.ofNat 12355698304,
    Int.negSucc 3307569793, Int.negSucc 7197597492, Int.ofNat 4430257619, Int.ofNat 3531697931, Int.negSucc 3189260274, Int.negSucc 1519627509, Int.ofNat 1810770885, Int.ofNat 522502298,
    Int.negSucc 869181831, Int.negSucc 102689618, Int.ofNat 344810180, Int.negSucc 14421167, Int.negSucc 104397030, Int.ofNat 12042552, Int.ofNat 26159961, Int.ofNat 4159353,
    Int.negSucc 14078817, Int.negSucc 2482684, Int.ofNat 10273721, Int.negSucc 3772705, Int.negSucc 2785501, Int.ofNat 3299486, Int.negSucc 1060567, Int.negSucc 434976,
    Int.ofNat 637989, Int.negSucc 324832, Int.ofNat 62093, Int.ofNat 36373, Int.negSucc 42290, Int.ofNat 24613, Int.negSucc 10599, Int.ofNat 3714,
    Int.negSucc 1102, Int.ofNat 282, Int.negSucc 63, Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 53339893861084, Int.ofNat 632269297433762, Int.negSucc 1601614946123321, Int.ofNat 1885640516845485, Int.negSucc 1077028894747988, Int.negSucc 153161445663059, Int.ofNat 860362630872332, Int.negSucc 740325266638563,
    Int.ofNat 204154376031719, Int.ofNat 212121040710510, Int.negSucc 315311949788999, Int.ofNat 226234905281837, Int.negSucc 113750675003851, Int.ofNat 46235024838082, Int.negSucc 16127125369842, Int.ofNat 3863507387737,
    Int.ofNat 108387790907, Int.negSucc 321222490439, Int.negSucc 130493137282, Int.ofNat 136445834558, Int.ofNat 21655812581, Int.negSucc 41176366561, Int.negSucc 15858747941, Int.ofNat 22621206328,
    Int.ofNat 16935180430, Int.negSucc 32541204735, Int.ofNat 3283420473, Int.ofNat 26313575302, Int.negSucc 18852254141, Int.negSucc 8057991699, Int.ofNat 18145336621, Int.negSucc 4373971638,
    Int.negSucc 10415492974, Int.ofNat 7108877475, Int.ofNat 4279807963, Int.negSucc 5141982782, Int.negSucc 1356289421, Int.ofNat 2696892700, Int.ofNat 352504490, Int.negSucc 1144059934,
    Int.negSucc 106042232, Int.ofNat 411320730, Int.ofNat 78390832, Int.negSucc 143395649, Int.negSucc 78126349, Int.ofNat 76991350, Int.ofNat 51230242, Int.negSucc 62522991,
    Int.negSucc 8619537, Int.ofNat 37867618, Int.negSucc 15095624, Int.negSucc 8339998, Int.ofNat 11118713, Int.negSucc 3990407, Int.negSucc 1117281, Int.ofNat 2006898,
    Int.negSucc 1092329, Int.ofNat 256308, Int.ofNat 76705, Int.negSucc 112401, Int.ofNat 66885, Int.negSucc 28350, Int.ofNat 9538, Int.negSucc 2644,
    Int.ofNat 610, Int.negSucc 115, Int.ofNat 17, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p4 : List (List Int) := [
  [
    Int.ofNat 135584377416997, Int.negSucc 430054881318629, Int.ofNat 645681566463116, Int.negSucc 501129635563628, Int.ofNat 13228064269691, Int.ofNat 354788066552315, Int.negSucc 245378350965095, Int.negSucc 210010548011904,
    Int.ofNat 597367451815691, Int.negSucc 665312131337066, Int.ofNat 482525846126612, Int.negSucc 252776164176218, Int.ofNat 100784326470724, Int.negSucc 32699175095245, Int.ofNat 9144160621924, Int.negSucc 1789638665302,
    Int.negSucc 79226777879, Int.ofNat 96513444146, Int.ofNat 85252347987, Int.negSucc 55925423660, Int.negSucc 19423772264, Int.ofNat 27935357529, Int.negSucc 6059772009, Int.ofNat 1996387509,
    Int.negSucc 6565252473, Int.negSucc 2472883142, Int.ofNat 17128595305, Int.negSucc 12882003408, Int.negSucc 8015579164, Int.ofNat 17507094423, Int.negSucc 5624991997, Int.negSucc 10431005752,
    Int.ofNat 11037433801, Int.ofNat 2575318020, Int.negSucc 9225996281, Int.ofNat 1036262686, Int.ofNat 5481721828, Int.negSucc 1513912043, Int.negSucc 2666476567, Int.ofNat 977940347,
    Int.ofNat 1154331686, Int.negSucc 467616032, Int.negSucc 482464450, Int.ofNat 194090136, Int.ofNat 213776496, Int.negSucc 92999071, Int.negSucc 96396240, Int.ofNat 63712413,
    Int.ofNat 27825605, Int.negSucc 39587840, Int.ofNat 6427674, Int.ofNat 12091565, Int.negSucc 9111150, Int.ofNat 1466712, Int.ofNat 1831470, Int.negSucc 1579823,
    Int.ofNat 573520, Int.negSucc 18729, Int.negSucc 105336, Int.ofNat 72180, Int.negSucc 29030, Int.ofNat 7709, Int.negSucc 994, Int.negSucc 258,
    Int.ofNat 228, Int.negSucc 94, Int.ofNat 28, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 71879062079220, Int.negSucc 74137701473809, Int.ofNat 541630218417977, Int.negSucc 854204159843764, Int.ofNat 722958441460132, Int.negSucc 204400225280061, Int.negSucc 369755741642586, Int.ofNat 681023454611836,
    Int.negSucc 651845251409494, Int.ofNat 428764629334215, Int.negSucc 201606071143713, Int.ofNat 64096842132038, Int.negSucc 9465236992907, Int.negSucc 3281509100305, Int.ofNat 3051862523456, Int.negSucc 1055370967962,
    Int.negSucc 566999969, Int.ofNat 115084221850, Int.ofNat 30224143568, Int.negSucc 51839624410, Int.ofNat 3652932303, Int.ofNat 10730942559, Int.ofNat 1421094420, Int.negSucc 2599973677,
    Int.negSucc 9137337875, Int.ofNat 13521602481, Int.negSucc 2623642112, Int.negSucc 13076714314, Int.ofNat 14276823714, Int.ofNat 713120504, Int.negSucc 12013890450, Int.ofNat 8480128479,
    Int.ofNat 3266345584, Int.negSucc 9324606620, Int.ofNat 2471559375, Int.ofNat 5999362804, Int.negSucc 3577664960, Int.negSucc 2784084062, Int.ofNat 2503338021, Int.ofNat 986723525,
    Int.negSucc 1262592462, Int.negSucc 271528702, Int.ofNat 507491617, Int.ofNat 65574759, Int.negSucc 179819243, Int.negSucc 18109585, Int.ofNat 68094512, Int.negSucc 692104,
    Int.negSucc 26800619, Int.ofNat 8132922, Int.ofNat 6645569, Int.negSucc 5351762, Int.ofNat 220922, Int.ofNat 1478639, Int.negSucc 749018, Int.negSucc 59820,
    Int.ofNat 259522, Int.negSucc 145540, Int.ofNat 24284, Int.ofNat 22948, Int.negSucc 24361, Int.ofNat 14033, Int.negSucc 6048, Int.ofNat 2128,
    Int.negSucc 635, Int.ofNat 164, Int.negSucc 37, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 43481483188001, Int.ofNat 371111280984269, Int.negSucc 899222690811265, Int.ofNat 1064480474096561, Int.negSucc 638121449150609, Int.negSucc 32309385802987, Int.ofNat 440365849947021, Int.negSucc 408012253520757,
    Int.ofNat 139040123867844, Int.ofNat 83802076784421, Int.negSucc 149307626446772, Int.ofNat 112157660640853, Int.negSucc 58044193817409, Int.ofNat 24132556983103, Int.negSucc 8513965879802, Int.ofNat 2036923459179,
    Int.ofNat 50191278789, Int.negSucc 152338028704, Int.negSucc 78471062150, Int.ofNat 69546552935, Int.ofNat 21415068888, Int.negSucc 34975706826, Int.ofNat 3530906734, Int.ofNat 7661223670,
    Int.negSucc 26890966, Int.negSucc 1221623256, Int.negSucc 7703344251, Int.ofNat 10105072888, Int.ofNat 2645352355, Int.negSucc 12856466441, Int.ofNat 6920024468, Int.ofNat 5860472705,
    Int.negSucc 10372141628, Int.ofNat 1563067286, Int.ofNat 7860295042, Int.negSucc 4200504638, Int.negSucc 4060252741, Int.ofNat 3377407413, Int.ofNat 1581050278, Int.negSucc 1792926615,
    Int.negSucc 521693265, Int.ofNat 730881397, Int.ofNat 191761462, Int.negSucc 268498358, Int.negSucc 88898903, Int.ofNat 116137292, Int.ofNat 31198002, Int.negSucc 58769478,
    Int.ofNat 2349912, Int.ofNat 24025514, Int.negSucc 10900073, Int.negSucc 4134678, Int.ofNat 6216254, Int.negSucc 2152980, Int.negSucc 721454, Int.ofNat 1153991,
    Int.negSucc 593680, Int.ofNat 115686, Int.ofNat 62493, Int.negSucc 72860, Int.ofNat 41547, Int.negSucc 17329, Int.ofNat 5801, Int.negSucc 1614,
    Int.ofNat 377, Int.negSucc 73, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 89989596916887, Int.negSucc 264700130897576, Int.ofNat 383406020342678, Int.negSucc 318169811980912, Int.ofNat 72609718445729, Int.ofNat 119518919443515, Int.negSucc 75419827139336, Int.negSucc 140983214559722,
    Int.ofNat 323179120987929, Int.negSucc 346835279199113, Int.ofNat 248068944404744, Int.negSucc 129215485527535, Int.ofNat 51563424026830, Int.negSucc 16862266180640, Int.ofNat 4752497236183, Int.negSucc 916228231166,
    Int.negSucc 52926712562, Int.ofNat 52922193418, Int.ofNat 39561747383, Int.negSucc 19625759527, Int.negSucc 18467176061, Int.ofNat 14637172353, Int.ofNat 4647144366, Int.negSucc 10618433114,
    Int.ofNat 5583139561, Int.negSucc 550932717, Int.negSucc 414957932, Int.ofNat 4121482421, Int.negSucc 7503229131, Int.ofNat 2075858882, Int.ofNat 5810073719, Int.negSucc 7594512807,
    Int.ofNat 1042679164, Int.ofNat 7479797858, Int.negSucc 5104274788, Int.negSucc 4439935693, Int.ofNat 4952382151, Int.ofNat 1821037758, Int.negSucc 3090354718, Int.negSucc 536602423,
    Int.ofNat 1500845448, Int.ofNat 107068582, Int.negSucc 644590131, Int.ofNat 12519623, Int.ofNat 268574103, Int.negSucc 50363544, Int.negSucc 99789342, Int.ofNat 49373706,
    Int.ofNat 21611020, Int.negSucc 26997471, Int.ofNat 4314850, Int.ofNat 7046568, Int.negSucc 5084998, Int.ofNat 693527, Int.ofNat 1056648, Int.negSucc 842732,
    Int.ofNat 275440, Int.ofNat 13839, Int.negSucc 67065, Int.ofNat 41813, Int.negSucc 16063, Int.ofNat 4075, Int.negSucc 458, Int.negSucc 169,
    Int.ofNat 131, Int.negSucc 52, Int.ofNat 15, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 41184695337834, Int.negSucc 36683414196919, Int.ofNat 285997337716614, Int.negSucc 437158528761934, Int.ofNat 340141671282993, Int.negSucc 45755368728370, Int.negSucc 253262920061425, Int.ofNat 392127213391175,
    Int.negSucc 348507058372234, Int.ofNat 214937523028759, Int.negSucc 93186718577490, Int.ofNat 25443104500709, Int.negSucc 1381765895069, Int.negSucc 2862826669475, Int.ofNat 1897768504984, Int.negSucc 630707096476,
    Int.ofNat 17722859624, Int.ofNat 59129645857, Int.ofNat 13316050720, Int.negSucc 24114248475, Int.negSucc 3344687216, Int.ofNat 12914713313, Int.negSucc 4614045129, Int.negSucc 1119155274,
    Int.ofNat 2144721349, Int.negSucc 2305480677, Int.ofNat 3369607498, Int.negSucc 3874038134, Int.negSucc 1433331122, Int.ofNat 6508755622, Int.negSucc 4097681895, Int.negSucc 2002053790,
    Int.ofNat 6111400891, Int.negSucc 3080090038, Int.negSucc 4298123575, Int.ofNat 4522002059, Int.ofNat 1806183742, Int.negSucc 3335662394, Int.negSucc 377608185, Int.ofNat 1744638397,
    Int.negSucc 81683241, Int.negSucc 734267623, Int.ofNat 138086084, Int.ofNat 264687545, Int.negSucc 103142805, Int.negSucc 72722398, Int.ofNat 55821335, Int.ofNat 6431806,
    Int.negSucc 18868463, Int.ofNat 4508735, Int.ofNat 3333616, Int.negSucc 2007198, Int.negSucc 391710, Int.ofNat 751281, Int.negSucc 162696, Int.negSucc 204311,
    Int.ofNat 202160, Int.negSucc 81939, Int.ofNat 1809, Int.ofNat 21223, Int.negSucc 17421, Int.ofNat 9150, Int.negSucc 3736, Int.ofNat 1265,
    Int.negSucc 366, Int.ofNat 92, Int.negSucc 20, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 33941181694759, Int.ofNat 214969629413273, Int.negSucc 483627510575100, Int.ofNat 554125196226169, Int.negSucc 314079888724749, Int.negSucc 41882744823271, Int.ofNat 244015829125491, Int.negSucc 207963840181718,
    Int.ofNat 53710832558747, Int.ofNat 64817342613936, Int.negSucc 93045318758100, Int.ofNat 66295392145743, Int.negSucc 33208318900276, Int.ofNat 13389153752122, Int.negSucc 4599067733477, Int.ofNat 1087819619419,
    Int.ofNat 21590324337, Int.negSucc 82682431000, Int.negSucc 33915526694, Int.ofNat 31584917113, Int.ofNat 11920431483, Int.negSucc 15157032750, Int.negSucc 2843190793, Int.ofNat 9343786290,
    Int.negSucc 3810771345, Int.negSucc 2093671983, Int.ofNat 1638382962, Int.negSucc 1170036620, Int.ofNat 3157125039, Int.negSucc 1561893328, Int.negSucc 2398103638, Int.ofNat 4471920583,
    Int.negSucc 1732669300, Int.negSucc 4211082647, Int.ofNat 4067806284, Int.ofNat 2281859260, Int.negSucc 3639782765, Int.negSucc 744851185, Int.ofNat 2197008228, Int.ofNat 77428026,
    Int.negSucc 1055150818, Int.ofNat 99667481, Int.ofNat 438550865, Int.negSucc 111582155, Int.negSucc 153296793, Int.ofNat 75237247, Int.ofNat 38737849, Int.negSucc 36645440,
    Int.negSucc 4074586, Int.ofNat 14823186, Int.negSucc 3905642, Int.negSucc 4050032, Int.ofNat 3692802, Int.negSucc 757167, Int.negSucc 772126, Int.ofNat 780183,
    Int.negSucc 337544, Int.ofNat 40102, Int.ofNat 52485, Int.negSucc 48198, Int.ofNat 25450, Int.negSucc 10119, Int.ofNat 3260, Int.negSucc 874,
    Int.ofNat 196, Int.negSucc 36, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 57547089604506, Int.negSucc 147032394122967, Int.ofNat 184293190740450, Int.negSucc 137434590208215, Int.ofNat 21234139389334, Int.ofNat 51643746414961, Int.negSucc 6310657317849, Int.negSucc 111187439197103,
    Int.ofNat 195978377276914, Int.negSucc 194275336634991, Int.ofNat 133110603296067, Int.negSucc 67187108715359, Int.ofNat 26013253306088, Int.negSucc 8205266738776, Int.ofNat 2212872177329, Int.negSucc 402810089144,
    Int.negSucc 28369520246, Int.ofNat 22125487708, Int.ofNat 19575901881, Int.negSucc 10337830696, Int.negSucc 5234427978, Int.ofNat 3137038558, Int.ofNat 3364283123, Int.negSucc 3704654110,
    Int.negSucc 1283050019, Int.ofNat 3781808297, Int.negSucc 1803755055, Int.ofNat 341228402, Int.ofNat 1212730164, Int.negSucc 2408494321, Int.ofNat 1513149905, Int.ofNat 206363032,
    Int.negSucc 2601689551, Int.ofNat 2499748774, Int.ofNat 1725596896, Int.negSucc 3147912543, Int.negSucc 513534084, Int.ofNat 2308043045, Int.negSucc 146492879, Int.negSucc 1259034013,
    Int.ofNat 321699852, Int.ofNat 542900207, Int.negSucc 275054345, Int.negSucc 164835185, Int.ofNat 161319409, Int.ofNat 14424106, Int.negSucc 64967929, Int.ofNat 17393073,
    Int.ofNat 16226985, Int.negSucc 12287751, Int.negSucc 287813, Int.ofNat 4285769, Int.negSucc 2154680, Int.negSucc 121647, Int.ofNat 715872, Int.negSucc 424324,
    Int.ofNat 97880, Int.ofNat 32080, Int.negSucc 41322, Int.ofNat 21083, Int.negSucc 6725, Int.ofNat 1131, Int.ofNat 177, Int.negSucc 227,
    Int.ofNat 107, Int.negSucc 36, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20704407229671, Int.negSucc 31832886018238, Int.ofNat 180731526598580, Int.negSucc 260102220913555, Int.ofNat 185083426976366, Int.negSucc 1854071730771, Int.negSucc 165683554096892, Int.ofNat 227349568177806,
    Int.negSucc 185532812066094, Int.ofNat 103377126282556, Int.negSucc 37800295605630, Int.ofNat 6007344455895, Int.ofNat 2725012875473, Int.negSucc 2779151346691, Int.ofNat 1392067979134, Int.negSucc 418569896835,
    Int.ofNat 9069995832, Int.ofNat 38113039202, Int.ofNat 6814549286, Int.negSucc 13465468096, Int.negSucc 2129629804, Int.ofNat 5399465313, Int.ofNat 347953467, Int.negSucc 3312864880,
    Int.ofNat 2168969273, Int.ofNat 599131492, Int.negSucc 1152679217, Int.ofNat 796641390, Int.negSucc 1268295758, Int.ofNat 435792400, Int.ofNat 1031535472, Int.negSucc 1818902376,
    Int.ofNat 964941233, Int.ofNat 1735040664, Int.negSucc 2143728352, Int.negSucc 835270056, Int.ofNat 1956064485, Int.ofNat 90258560, Int.negSucc 1210594373, Int.ofNat 229450904,
    Int.ofNat 552011720, Int.negSucc 250241758, Int.negSucc 164448459, Int.ofNat 147115593, Int.ofNat 12943945, Int.negSucc 51550824, Int.ofNat 11424502, Int.ofNat 10729895,
    Int.negSucc 5028206, Int.negSucc 2325773, Int.ofNat 2126134, Int.ofNat 400790, Int.negSucc 1169341, Int.ofNat 534274, Int.ofNat 102627, Int.negSucc 267466,
    Int.ofNat 165822, Int.negSucc 45698, Int.negSucc 10747, Int.ofNat 20263, Int.negSucc 13602, Int.ofNat 6479, Int.negSucc 2477, Int.ofNat 797,
    Int.negSucc 221, Int.ofNat 53, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p5 : List (List Int) := [
  [
    Int.negSucc 24267615604219, Int.ofNat 121532252945813, Int.negSucc 250617340883853, Int.ofNat 272303976487347, Int.negSucc 136893378534570, Int.negSucc 45374411337715, Int.ofNat 134424348595052, Int.negSucc 96815487030784,
    Int.ofNat 6128596847210, Int.ofNat 54646876015090, Int.negSucc 62123912272058, Int.ofNat 41006075919570, Int.negSucc 19508536324423, Int.ofNat 7487065477004, Int.negSucc 2464701781036, Int.ofNat 573388971280,
    Int.ofNat 5832459794, Int.negSucc 41597483353, Int.negSucc 16691536461, Int.ofNat 16873983798, Int.ofNat 3764422661, Int.negSucc 6099154639, Int.negSucc 1056505743, Int.ofNat 3457160179,
    Int.ofNat 81272567, Int.negSucc 2558913115, Int.ofNat 1063336905, Int.ofNat 424008492, Int.negSucc 836398099, Int.ofNat 687906249, Int.negSucc 300911076, Int.ofNat 153808678,
    Int.ofNat 870169987, Int.negSucc 1327042121, Int.negSucc 610718954, Int.ofNat 1658753335, Int.ofNat 94446301, Int.negSucc 1279818606, Int.ofNat 248105128, Int.ofNat 704271092,
    Int.negSucc 319999378, Int.negSucc 262185386, Int.ofNat 219627783, Int.ofNat 48263445, Int.negSucc 99331148, Int.ofNat 8194243, Int.ofNat 34469692, Int.negSucc 12139313,
    Int.negSucc 10102019, Int.ofNat 8885245, Int.ofNat 96714, Int.negSucc 3662325, Int.ofNat 2183631, Int.negSucc 111255, Int.negSucc 648999, Int.ofNat 494492,
    Int.negSucc 175943, Int.ofNat 1517, Int.ofNat 40740, Int.negSucc 30821, Int.ofNat 14980, Int.negSucc 5611, Int.ofNat 1711, Int.negSucc 432,
    Int.ofNat 89, Int.negSucc 14, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 33013098751020, Int.negSucc 70363893661235, Int.ofNat 64333407691234, Int.negSucc 24665610827649, Int.negSucc 27386788742611, Int.ofNat 39893010134189, Int.ofNat 8067873273273, Int.negSucc 79758516493241,
    Int.ofNat 120838425361886, Int.negSucc 111442552262150, Int.ofNat 72674210438965, Int.negSucc 35069711949831, Int.ofNat 12832907374316, Int.negSucc 3711601405637, Int.ofNat 892485236883, Int.negSucc 148626528350,
    Int.negSucc 7686974386, Int.ofNat 6114639967, Int.ofNat 6425386852, Int.negSucc 3158853931, Int.negSucc 1472532263, Int.ofNat 1579145590, Int.ofNat 132615392, Int.negSucc 482346727,
    Int.negSucc 655622504, Int.ofNat 551698615, Int.ofNat 289280763, Int.negSucc 672226660, Int.ofNat 582259359, Int.ofNat 140225172, Int.negSucc 523000116, Int.ofNat 447536917,
    Int.negSucc 259827325, Int.negSucc 537091316, Int.ofNat 863271474, Int.ofNat 206315737, Int.negSucc 916580282, Int.ofNat 173255860, Int.ofNat 586418434, Int.negSucc 325658031,
    Int.negSucc 210205763, Int.ofNat 246771517, Int.ofNat 5468456, Int.negSucc 108369522, Int.ofNat 37096815, Int.ofNat 27938621, Int.negSucc 23191735, Int.negSucc 2083125,
    Int.ofNat 9314861, Int.negSucc 3087008, Int.negSucc 2009675, Int.ofNat 2168740, Int.negSucc 547709, Int.negSucc 365396, Int.ofNat 393365, Int.negSucc 153907,
    Int.ofNat 2014, Int.ofNat 33872, Int.negSucc 22550, Int.ofNat 8177, Int.negSucc 1327, Int.negSucc 461, Int.ofNat 485, Int.negSucc 241,
    Int.ofNat 88, Int.negSucc 26, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 9068145334916, Int.negSucc 25755832738543, Int.ofNat 112836329957078, Int.negSucc 153926021258893, Int.ofNat 101879391937278, Int.ofNat 8470519448496, Int.negSucc 100628578389555, Int.ofNat 126325578041756,
    Int.negSucc 94808646210845, Int.ofNat 46565695847736, Int.negSucc 12554726704415, Int.negSucc 1294095473494, Int.ofNat 3428133246845, Int.negSucc 2176301491426, Int.ofNat 946835033380, Int.negSucc 265532442792,
    Int.ofNat 5067007708, Int.ofNat 22009195326, Int.ofNat 5397684675, Int.negSucc 8405374518, Int.negSucc 958619942, Int.ofNat 2857648205, Int.ofNat 9880562, Int.negSucc 1369099036,
    Int.ofNat 217205010, Int.ofNat 899987445, Int.negSucc 430913805, Int.negSucc 216323384, Int.ofNat 374133213, Int.negSucc 174404041, Int.negSucc 27504562, Int.negSucc 30241706,
    Int.negSucc 283278381, Int.ofNat 486015132, Int.ofNat 261442114, Int.negSucc 728369294, Int.ofNat 18214003, Int.ofNat 588563485, Int.negSucc 228812660, Int.negSucc 271056810,
    Int.ofNat 217418569, Int.ofNat 51586742, Int.negSucc 106905251, Int.ofNat 12071773, Int.ofNat 33893958, Int.negSucc 11123632, Int.negSucc 9992964, Int.ofNat 6302459,
    Int.ofNat 2691089, Int.negSucc 3943312, Int.ofNat 709867, Int.ofNat 1306983, Int.negSucc 1113567, Int.ofNat 251976, Int.ofNat 218306, Int.negSucc 244474,
    Int.ofNat 117918, Int.negSucc 21393, Int.negSucc 14251, Int.ofNat 16365, Int.negSucc 9721, Int.ofNat 4311, Int.negSucc 1564, Int.ofNat 482,
    Int.negSucc 128, Int.ofNat 30, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 15636632033341, Int.ofNat 65360279674197, Int.negSucc 122679150566430, Int.ofNat 123516139629183, Int.negSucc 48873308778674, Int.negSucc 40214225159111, Int.ofNat 73875517521301, Int.negSucc 42258978572274,
    Int.negSucc 10433940985827, Int.ofNat 40655196783790, Int.negSucc 39906851216803, Int.ofNat 24716639019876, Int.negSucc 11184433184817, Int.ofNat 4068053017758, Int.negSucc 1276081590390, Int.ofNat 293813282594,
    Int.negSucc 1604972399, Int.negSucc 20342185156, Int.negSucc 6801897235, Int.ofNat 7895167290, Int.ofNat 1331557924, Int.negSucc 3128763914, Int.ofNat 61067461, Int.ofNat 1324485279,
    Int.negSucc 110001711, Int.negSucc 648800494, Int.ofNat 128398605, Int.ofNat 405815186, Int.negSucc 264865259, Int.negSucc 257368484, Int.ofNat 289935921, Int.ofNat 7488027,
    Int.negSucc 35180936, Int.ofNat 142879329, Int.negSucc 318111715, Int.negSucc 992015, Int.ofNat 416077740, Int.negSucc 215297679, Int.negSucc 236242998, Int.ofNat 249542802,
    Int.ofNat 41961446, Int.negSucc 147681790, Int.ofNat 29162689, Int.ofNat 57537699, Int.negSucc 29120213, Int.negSucc 16841769, Int.ofNat 18221797, Int.ofNat 1062677,
    Int.negSucc 8745531, Int.ofNat 3868478, Int.ofNat 1570202, Int.negSucc 2509803, Int.ofNat 1031855, Int.ofNat 182018, Int.negSucc 465633, Int.ofNat 282480,
    Int.negSucc 79033, Int.negSucc 13034, Int.ofNat 28162, Int.negSucc 18316, Int.ofNat 8224, Int.negSucc 2889, Int.ofNat 824, Int.negSucc 191,
    Int.ofNat 34, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 18216312951452, Int.negSucc 31813365289923, Int.ofNat 14934095362835, Int.ofNat 12679676012364, Int.negSucc 32968230875357, Int.ofNat 24206612955188, Int.ofNat 13488691292197, Int.negSucc 54546218242413,
    Int.ofNat 72337185302572, Int.negSucc 61996982966807, Int.ofNat 38273154367071, Int.negSucc 17517644842953, Int.ofNat 5980678873004, Int.negSucc 1537480915501, Int.ofNat 302616644886, Int.negSucc 38366808674,
    Int.negSucc 2038292442, Int.ofNat 493349919, Int.ofNat 1175465685, Int.negSucc 299056781, Int.negSucc 213829647, Int.ofNat 274996355, Int.ofNat 35282176, Int.negSucc 131151203,
    Int.negSucc 20135887, Int.ofNat 42325863, Int.negSucc 7520096, Int.ofNat 393061, Int.negSucc 81214449, Int.ofNat 81995220, Int.ofNat 41691960, Int.negSucc 100946337,
    Int.ofNat 142824486, Int.negSucc 110510244, Int.negSucc 129762415, Int.ofNat 278044676, Int.negSucc 67893125, Int.negSucc 197194150, Int.ofNat 163500973, Int.ofNat 38051255,
    Int.negSucc 109275316, Int.ofNat 29524764, Int.ofNat 37899203, Int.negSucc 26717760, Int.negSucc 6526161, Int.ofNat 13316096, Int.negSucc 1936515, Int.negSucc 4989344,
    Int.ofNat 3054529, Int.ofNat 588256, Int.negSucc 1565908, Int.ofNat 696139, Int.ofNat 133300, Int.negSucc 320064, Int.ofNat 170459, Int.negSucc 23036,
    Int.negSucc 29066, Int.ofNat 25077, Int.negSucc 10347, Int.ofNat 1725, Int.ofNat 870, Int.negSucc 923, Int.ofNat 493, Int.negSucc 196,
    Int.ofNat 64, Int.negSucc 17, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2757555010976, Int.negSucc 20502536333498, Int.ofNat 70777607755338, Int.negSucc 91054528052037, Int.ofNat 55612450157112, Int.ofNat 10486849504916, Int.negSucc 60409174211998, Int.ofNat 68954489744921,
    Int.negSucc 46356269801455, Int.ofNat 18305240712376, Int.negSucc 1314868827113, Int.negSucc 3740891141428, Int.ofNat 3118392099202, Int.negSucc 1596276556420, Int.ofNat 629486913118, Int.negSucc 167865545714,
    Int.ofNat 3074607951, Int.ofNat 13076434292, Int.ofNat 3415187668, Int.negSucc 4899944320, Int.negSucc 676562126, Int.ofNat 1828056492, Int.negSucc 18175639, Int.negSucc 812979438,
    Int.ofNat 192316852, Int.ofNat 314759984, Int.negSucc 116918521, Int.negSucc 173102476, Int.ofNat 74643366, Int.ofNat 197307911, Int.negSucc 159439998, Int.negSucc 53469999,
    Int.ofNat 67280356, Int.negSucc 51146600, Int.ofNat 135735462, Int.negSucc 50746069, Int.negSucc 163834723, Int.ofNat 147513907, Int.ofNat 59260778, Int.negSucc 120750613,
    Int.ofNat 8241261, Int.ofNat 58965067, Int.negSucc 18595722, Int.negSucc 23819037, Int.ofNat 14635836, Int.ofNat 7869468, Int.negSucc 10146138, Int.ofNat 315377,
    Int.ofNat 4756224, Int.negSucc 2747516, Int.negSucc 438510, Int.ofNat 1413153, Int.negSucc 785982, Int.ofNat 43557, Int.ofNat 232998, Int.negSucc 187319,
    Int.ofNat 74285, Int.negSucc 6475, Int.negSucc 13588, Int.ofNat 12103, Int.negSucc 6558, Int.ofNat 2741, Int.negSucc 949, Int.ofNat 280,
    Int.negSucc 72, Int.ofNat 16, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10329593746236, Int.ofNat 35526604373062, Int.negSucc 58922008068043, Int.ofNat 54352858510686, Int.negSucc 16045356362454, Int.negSucc 24172779271061, Int.ofNat 33860057674048, Int.negSucc 12463951792620,
    Int.negSucc 15232521043541, Int.ofNat 28088183432332, Int.negSucc 24331215263620, Int.ofNat 14167996985799, Int.negSucc 6114617435643, Int.ofNat 2119081312833, Int.negSucc 633871022199, Int.ofNat 141619694062,
    Int.negSucc 1283922056, Int.negSucc 9346398622, Int.negSucc 2960027679, Int.ofNat 3586932124, Int.ofNat 509418285, Int.negSucc 1362620853, Int.negSucc 5220436, Int.ofNat 615913660,
    Int.negSucc 104362506, Int.negSucc 306285135, Int.ofNat 147947684, Int.ofNat 73273590, Int.negSucc 8879570, Int.negSucc 96215075, Int.ofNat 2230337, Int.ofNat 129143691,
    Int.negSucc 100555781, Int.ofNat 2519394, Int.ofNat 45035120, Int.negSucc 74862295, Int.ofNat 67764127, Int.ofNat 20850934, Int.negSucc 83332017, Int.ofNat 29444701,
    Int.ofNat 43983113, Int.negSucc 33955633, Int.negSucc 14549572, Int.ofNat 23552887, Int.ofNat 446982, Int.negSucc 13160900, Int.ofNat 5328824, Int.ofNat 4285114,
    Int.negSucc 4938745, Int.ofNat 883085, Int.ofNat 1610766, Int.negSucc 1424430, Int.ofNat 370723, Int.ofNat 235108, Int.negSucc 290061, Int.ofNat 143993,
    Int.negSucc 28217, Int.negSucc 14754, Int.ofNat 17440, Int.negSucc 9943, Int.ofNat 4091, Int.negSucc 1320, Int.ofNat 338, Int.negSucc 65,
    Int.ofNat 7, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 8881555460085, Int.negSucc 10568608653657, Int.negSucc 7161729562479, Int.ofNat 24415462442199, Int.negSucc 27789917441366, Int.ofNat 11668812071585, Int.ofNat 15285734444036, Int.negSucc 36466346498996,
    Int.ofNat 41202127056261, Int.negSucc 31753744381495, Int.ofNat 17898693246991, Int.negSucc 7425474134129, Int.ofNat 2191068225311, Int.negSucc 406615329169, Int.ofNat 18249546411, Int.ofNat 13093086792,
    Int.negSucc 452305440, Int.negSucc 2111858987, Int.negSucc 484359111, Int.ofNat 776450817, Int.ofNat 203409415, Int.negSucc 277964018, Int.negSucc 75321197, Int.ofNat 163060125,
    Int.negSucc 62722879, Int.negSucc 8370876, Int.negSucc 6045646, Int.ofNat 38525943, Int.ofNat 9108713, Int.negSucc 90129709, Int.ofNat 75861681, Int.negSucc 4333451,
    Int.negSucc 19565479, Int.ofNat 29092532, Int.negSucc 59445036, Int.ofNat 37536899, Int.ofNat 38007240, Int.negSucc 57743981, Int.ofNat 2514080, Int.ofNat 33335876,
    Int.negSucc 11827628, Int.negSucc 14334339, Int.ofNat 9685785, Int.ofNat 5468393, Int.negSucc 7454245, Int.ofNat 23365, Int.ofNat 4088066, Int.negSucc 2273915,
    Int.negSucc 635251, Int.ofNat 1436088, Int.negSucc 672481, Int.negSucc 112955, Int.ofNat 324028, Int.negSucc 186983, Int.ofNat 28467, Int.ofNat 35287,
    Int.negSucc 33085, Int.ofNat 14615, Int.negSucc 2507, Int.negSucc 1539, Int.ofNat 1698, Int.negSucc 969, Int.ofNat 414, Int.negSucc 145,
    Int.ofNat 43, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p6 : List (List Int) := [
  [
    Int.ofNat 616665961988, Int.negSucc 15547931300876, Int.ofNat 42553004348787, Int.negSucc 51775518238327, Int.ofNat 30275565593586, Int.ofNat 6001196386335, Int.negSucc 30827259311938, Int.ofNat 32351985416192,
    Int.negSucc 18600485289700, Int.ofNat 4252229716505, Int.ofNat 2866981377874, Int.negSucc 3725126802560, Int.ofNat 2310686756799, Int.negSucc 1047715150466, Int.ofNat 385031508567, Int.negSucc 97119327689,
    Int.ofNat 798610913, Int.ofNat 7132169075, Int.ofNat 2343203869, Int.negSucc 2762260611, Int.negSucc 512587971, Int.ofNat 1023071762, Int.ofNat 88569369, Int.negSucc 489577386,
    Int.ofNat 73915526, Int.ofNat 231138515, Int.negSucc 98093714, Int.negSucc 69242210, Int.ofNat 5924393, Int.ofNat 95195936, Int.negSucc 28555223, Int.negSucc 84165397,
    Int.ofNat 57188784, Int.ofNat 14066188, Int.negSucc 2885816, Int.negSucc 3725377, Int.negSucc 33617262, Int.ofNat 21872419, Int.ofNat 27349931, Int.negSucc 23302534,
    Int.negSucc 15984205, Int.ofNat 18664970, Int.ofNat 7723481, Int.negSucc 15117642, Int.ofNat 322065, Int.ofNat 9317367, Int.negSucc 4829184, Int.negSucc 2383431,
    Int.ofNat 3817211, Int.negSucc 1267375, Int.negSucc 823088, Int.ofNat 1066835, Int.negSucc 437566, Int.negSucc 58243, Int.ofNat 185336, Int.negSucc 121231,
    Int.ofNat 39946, Int.ofNat 993, Int.negSucc 10420, Int.ofNat 7849, Int.negSucc 3935, Int.ofNat 1555, Int.negSucc 513, Int.ofNat 145,
    Int.negSucc 35, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5781859292169, Int.ofNat 16352140192581, Int.negSucc 22811493902209, Int.ofNat 18053603776977, Int.negSucc 1951098237972, Int.negSucc 11742613841147, Int.ofNat 11341580830228, Int.ofNat 700006263497,
    Int.negSucc 12663876052514, Int.ofNat 16372918093963, Int.negSucc 12666730004493, Int.ofNat 6903543828045, Int.negSucc 2818911628053, Int.ofNat 919636302815, Int.negSucc 257577238467, Int.ofNat 54601220352,
    Int.negSucc 599720846, Int.negSucc 3281356923, Int.negSucc 1088961239, Int.ofNat 1267765674, Int.ofNat 164275482, Int.negSucc 472186097, Int.ofNat 21469983, Int.ofNat 187662877,
    Int.negSucc 6218678, Int.negSucc 131123381, Int.ofNat 57575930, Int.ofNat 26294123, Int.negSucc 19929398, Int.negSucc 1526810, Int.negSucc 18908443, Int.ofNat 39842981,
    Int.negSucc 12240363, Int.negSucc 21597237, Int.ofNat 17128551, Int.negSucc 4604763, Int.ofNat 3599455, Int.ofNat 3347272, Int.negSucc 9349914, Int.ofNat 251542,
    Int.ofNat 7290763, Int.negSucc 111243, Int.negSucc 6949208, Int.ofNat 2193845, Int.ofNat 4990825, Int.negSucc 4421705, Int.negSucc 707677, Int.ofNat 3136766,
    Int.negSucc 1709016, Int.negSucc 378492, Int.ofNat 1038043, Int.negSucc 588249, Int.ofNat 35604, Int.ofNat 177984, Int.negSucc 143768, Int.ofNat 55674,
    Int.negSucc 3436, Int.negSucc 10932, Int.ofNat 8880, Int.negSucc 4361, Int.ofNat 1581, Int.negSucc 436, Int.ofNat 85, Int.negSucc 6,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3409574432654, Int.negSucc 1282897256695, Int.negSucc 11003862663587, Int.ofNat 20220655002870, Int.negSucc 18437763923876, Int.ofNat 5807866791432, Int.ofNat 9764974594275, Int.negSucc 19319475706162,
    Int.ofNat 19555915355826, Int.negSucc 13661657599923, Int.ofNat 6926817121928, Int.negSucc 2480941873316, Int.ofNat 530339062814, Int.ofNat 10612332098, Int.negSucc 59912245923, Int.ofNat 21417566172,
    Int.ofNat 422359044, Int.negSucc 2004864564, Int.negSucc 893052274, Int.ofNat 826193221, Int.ofNat 279667418, Int.negSucc 313627374, Int.negSucc 104461960, Int.ofNat 182153931,
    Int.negSucc 17690287, Int.negSucc 72063860, Int.ofNat 18528402, Int.ofNat 32564549, Int.ofNat 5104218, Int.negSucc 51820050, Int.ofNat 23969307, Int.ofNat 26247711,
    Int.negSucc 18410234, Int.negSucc 7716987, Int.negSucc 3895078, Int.ofNat 13657601, Int.ofNat 4990024, Int.negSucc 11592402, Int.negSucc 3274721, Int.ofNat 5943141,
    Int.ofNat 5566744, Int.negSucc 6533593, Int.negSucc 3648876, Int.ofNat 7405018, Int.negSucc 1416403, Int.negSucc 3944996, Int.ofNat 3263465, Int.negSucc 34164,
    Int.negSucc 1526300, Int.ofNat 1033257, Int.negSucc 83929, Int.negSucc 331880, Int.ofNat 262611, Int.negSucc 77299, Int.negSucc 25708, Int.ofNat 41258,
    Int.negSucc 23346, Int.ofNat 6732, Int.ofNat 604, Int.negSucc 1992, Int.ofNat 1393, Int.negSucc 673, Int.ofNat 260, Int.negSucc 85,
    Int.ofNat 24, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 969653947166, Int.negSucc 8396034795027, Int.ofNat 20445631039876, Int.negSucc 24238504792272, Int.ofNat 14224085766813, Int.ofNat 1971708930412, Int.negSucc 12517949347527, Int.ofNat 12591782027493,
    Int.negSucc 6318235414269, Int.ofNat 332333945962, Int.ofNat 2210002227709, Int.negSucc 2087207729208, Int.ofNat 1185087589343, Int.negSucc 514223901074, Int.ofNat 183237976814, Int.negSucc 44493142854,
    Int.negSucc 91217882, Int.ofNat 3101609107, Int.ofNat 1275091110, Int.negSucc 1242919081, Int.negSucc 312937831, Int.ofNat 474822823, Int.ofNat 68962375, Int.negSucc 224212584,
    Int.ofNat 4695550, Int.ofNat 122764609, Int.negSucc 37596165, Int.negSucc 42494891, Int.ofNat 9170858, Int.ofNat 37229050, Int.negSucc 8274432, Int.negSucc 35497893,
    Int.ofNat 14928695, Int.ofNat 16729056, Int.negSucc 1026884, Int.negSucc 12373847, Int.negSucc 5317752, Int.ofNat 11210852, Int.ofNat 2537855, Int.negSucc 4404875,
    Int.negSucc 3664606, Int.ofNat 1376688, Int.ofNat 5843419, Int.negSucc 3928358, Int.negSucc 3185605, Int.ofNat 4885705, Int.negSucc 987148, Int.negSucc 2184638,
    Int.ofNat 1960408, Int.negSucc 293240, Int.negSucc 650144, Int.ofNat 578286, Int.negSucc 175817, Int.negSucc 70370, Int.ofNat 108935, Int.negSucc 61483,
    Int.ofNat 16919, Int.ofNat 2691, Int.negSucc 6069, Int.ofNat 4099, Int.negSucc 1942, Int.ofNat 736, Int.negSucc 234, Int.ofNat 63,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2465111622161, Int.ofNat 6235045236001, Int.negSucc 7602299103906, Int.ofNat 5096985731647, Int.ofNat 703255403260, Int.negSucc 4778682529032, Int.ofNat 3462823497354, Int.ofNat 1663812569182,
    Int.negSucc 6066207591962, Int.ofNat 6992700811826, Int.negSucc 5143550804981, Int.ofNat 2709056980538, Int.negSucc 1070610308173, Int.ofNat 335021949456, Int.negSucc 89059905160, Int.ofNat 18126622569,
    Int.negSucc 326799595, Int.negSucc 981516306, Int.negSucc 306002465, Int.ofNat 364907769, Int.ofNat 38218234, Int.negSucc 137696077, Int.ofNat 19277437, Int.ofNat 43227446,
    Int.ofNat 2395759, Int.negSucc 35847556, Int.ofNat 13933036, Int.ofNat 8027486, Int.negSucc 6629732, Int.ofNat 2347493, Int.negSucc 6702108, Int.ofNat 8734508,
    Int.negSucc 1358099, Int.negSucc 3482755, Int.ofNat 1025315, Int.negSucc 1522680, Int.ofNat 4808983, Int.negSucc 2762320, Int.negSucc 1810750, Int.ofNat 2899484,
    Int.negSucc 2180796, Int.ofNat 1732454, Int.ofNat 4725, Int.negSucc 2456161, Int.ofNat 2636160, Int.negSucc 366453, Int.negSucc 1552270, Int.ofNat 1471512,
    Int.negSucc 301633, Int.negSucc 490957, Int.ofNat 509538, Int.negSucc 188425, Int.negSucc 46255, Int.ofNat 99549, Int.negSucc 61357, Int.ofNat 18159,
    Int.ofNat 2281, Int.negSucc 6034, Int.ofNat 4001, Int.negSucc 1767, Int.ofNat 581, Int.negSucc 139, Int.ofNat 19, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1217285035858, Int.ofNat 107894399521, Int.negSucc 5663884790129, Int.ofNat 9656153743427, Int.negSucc 8637409502017, Int.ofNat 2971855988739, Int.ofNat 3706709329575, Int.negSucc 7635653298137,
    Int.ofNat 7649665350551, Int.negSucc 5234849778574, Int.ofNat 2574299556681, Int.negSucc 870067473426, Int.ofNat 150394233381, Int.ofNat 31476679008, Int.negSucc 33791376721, Int.ofNat 10480253236,
    Int.ofNat 481511874, Int.negSucc 916166891, Int.negSucc 541348989, Int.ofNat 404752386, Int.ofNat 172379598, Int.negSucc 163579155, Int.negSucc 63319422, Int.ofNat 93901353,
    Int.ofNat 3442300, Int.negSucc 45826247, Int.ofNat 8019769, Int.ofNat 21010355, Int.negSucc 635024, Int.negSucc 23318624, Int.ofNat 9669501, Int.ofNat 13539536,
    Int.negSucc 7065908, Int.negSucc 6615626, Int.negSucc 1541635, Int.ofNat 9484188, Int.negSucc 297815, Int.negSucc 6466576, Int.ofNat 2283874, Int.negSucc 77694,
    Int.ofNat 1940530, Int.negSucc 49847, Int.negSucc 3858695, Int.ofNat 3231032, Int.ofNat 811889, Int.negSucc 2826338, Int.ofNat 1518271, Int.ofNat 424762,
    Int.negSucc 1016858, Int.ofNat 529186, Int.ofNat 30481, Int.negSucc 215408, Int.ofNat 143241, Int.negSucc 34583, Int.negSucc 17409, Int.ofNat 22230,
    Int.negSucc 11720, Int.ofNat 3189, Int.ofNat 329, Int.negSucc 932, Int.ofNat 630, Int.negSucc 297, Int.ofNat 112, Int.negSucc 36,
    Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 405170262561, Int.negSucc 3359532803377, Int.ofNat 8204768568361, Int.negSucc 9978753342264, Int.ofNat 6363567922101, Int.negSucc 76463001732, Int.negSucc 4359547400406, Int.ofNat 4873931714648,
    Int.negSucc 2784863256154, Int.ofNat 540098557529, Int.ofNat 558112513703, Int.negSucc 661266700448, Int.ofNat 409965574462, Int.negSucc 189014295474, Int.ofNat 69378221148, Int.negSucc 16444653004,
    Int.negSucc 341333247, Int.ofNat 1079997573, Int.ofNat 614659156, Int.negSucc 452554442, Int.negSucc 179226648, Int.ofNat 184818760, Int.ofNat 50793905, Int.negSucc 88585846,
    Int.negSucc 12950134, Int.ofNat 52845195, Int.negSucc 7776760, Int.negSucc 21926214, Int.ofNat 2178914, Int.ofNat 16519005, Int.negSucc 1223008, Int.negSucc 16007507,
    Int.ofNat 4997660, Int.ofNat 7035426, Int.ofNat 911736, Int.negSucc 4752094, Int.negSucc 4511230, Int.ofNat 6716979, Int.ofNat 364663, Int.negSucc 2880372,
    Int.ofNat 872770, Int.negSucc 1267846, Int.ofNat 2116082, Int.ofNat 96603, Int.negSucc 2552679, Int.ofNat 1973288, Int.ofNat 276438, Int.negSucc 1386040,
    Int.ofNat 869599, Int.ofNat 22792, Int.negSucc 392306, Int.ofNat 280399, Int.negSucc 65433, Int.negSucc 45496, Int.ofNat 54862, Int.negSucc 28602,
    Int.ofNat 7158, Int.ofNat 1626, Int.negSucc 2905, Int.ofNat 1890, Int.negSucc 880, Int.ofNat 330, Int.negSucc 104, Int.ofNat 28,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 586429023688, Int.ofNat 1134757840535, Int.negSucc 700297787157, Int.negSucc 450675805732, Int.ofNat 1741182865799, Int.negSucc 2037244154297, Int.ofNat 909803873696, Int.ofNat 834538870964,
    Int.negSucc 1989978745426, Int.ofNat 2055215877240, Int.negSucc 1413873212824, Int.ofNat 703849721644, Int.negSucc 260167640311, Int.ofNat 72899052127, Int.negSucc 16001576995, Int.ofNat 2589709788,
    Int.negSucc 132620581, Int.negSucc 26584306, Int.negSucc 7132910, Int.negSucc 5349367, Int.negSucc 4930907, Int.ofNat 4810816, Int.ofNat 7440550, Int.negSucc 10646353,
    Int.ofNat 5596769, Int.ofNat 921152, Int.negSucc 1797590, Int.negSucc 1555660, Int.ofNat 468843, Int.ofNat 5077711, Int.negSucc 6109604, Int.ofNat 529933,
    Int.ofNat 2510815, Int.negSucc 270048, Int.ofNat 569420, Int.negSucc 3761086, Int.ofNat 2920024, Int.ofNat 992667, Int.negSucc 2510302, Int.ofNat 1888973,
    Int.negSucc 1418803, Int.ofNat 403547, Int.ofNat 1443155, Int.negSucc 2154648, Int.ofNat 873291, Int.ofNat 779978, Int.negSucc 1199713, Int.ofNat 539313,
    Int.ofNat 169638, Int.negSucc 377039, Int.ofNat 223554, Int.negSucc 30155, Int.negSucc 55048, Int.ofNat 52442, Int.negSucc 24163, Int.ofNat 4239,
    Int.ofNat 2838, Int.negSucc 3141, Int.ofNat 1773, Int.negSucc 723, Int.ofNat 227, Int.negSucc 53, Int.ofNat 7, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p7 : List (List Int) := [
  [
    Int.ofNat 123985106594, Int.ofNat 625496558668, Int.negSucc 2465382670879, Int.ofNat 3623457931572, Int.negSucc 3016752522978, Int.ofNat 983441030603, Int.ofNat 1149983761922, Int.negSucc 2244132013842,
    Int.ofNat 2114290023738, Int.negSucc 1343174657591, Int.ofNat 592798749036, Int.negSucc 158052611288, Int.negSucc 1484888859, Int.ofNat 27124069310, Int.negSucc 15492140191, Int.ofNat 3964284175,
    Int.ofNat 307619676, Int.negSucc 276234405, Int.negSucc 258103394, Int.ofNat 132348856, Int.ofNat 88286882, Int.negSucc 58010966, Int.negSucc 33942398, Int.ofNat 33805883,
    Int.ofNat 10028472, Int.negSucc 20702879, Int.ofNat 663328, Int.ofNat 8830829, Int.ofNat 1629866, Int.negSucc 9120315, Int.ofNat 813638, Int.ofNat 7551425,
    Int.negSucc 2764160, Int.negSucc 2184760, Int.negSucc 1700305, Int.ofNat 2987223, Int.ofNat 2037955, Int.negSucc 3779156, Int.ofNat 1002351, Int.ofNat 267507,
    Int.negSucc 96774, Int.ofNat 1163156, Int.negSucc 1939556, Int.ofNat 606476, Int.ofNat 1184007, Int.negSucc 1369547, Int.ofNat 322986, Int.ofNat 482903,
    Int.negSucc 500863, Int.ofNat 154579, Int.ofNat 83582, Int.negSucc 115160, Int.ofNat 55224, Int.negSucc 4501, Int.negSucc 12573, Int.ofNat 10387,
    Int.negSucc 4464, Int.ofNat 846, Int.ofNat 356, Int.negSucc 438, Int.ofNat 256, Int.negSucc 111, Int.ofNat 39, Int.negSucc 12,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 101484571919, Int.ofNat 199952533099, Int.negSucc 216073220624, Int.ofNat 290637187860, Int.negSucc 412812098630, Int.ofNat 509697911051, Int.negSucc 506702061752, Int.ofNat 395130244697,
    Int.negSucc 235395167568, Int.ofNat 100364279339, Int.negSucc 23702348323, Int.negSucc 3908920766, Int.ofNat 7126270781, Int.negSucc 3775314768, Int.ofNat 992827882, Int.ofNat 28677707,
    Int.negSucc 52779750, Int.negSucc 61056146, Int.ofNat 31230562, Int.ofNat 22526662, Int.negSucc 14481228, Int.negSucc 8707891, Int.ofNat 6979969, Int.ofNat 5345966,
    Int.negSucc 7583319, Int.ofNat 1078762, Int.ofNat 2143347, Int.ofNat 265515, Int.negSucc 1606645, Int.negSucc 1289016, Int.ofNat 3941406, Int.negSucc 2051487,
    Int.negSucc 620231, Int.ofNat 108257, Int.ofNat 102920, Int.ofNat 1893301, Int.negSucc 2343889, Int.ofNat 445776, Int.ofNat 793979, Int.negSucc 871448,
    Int.ofNat 1078522, Int.negSucc 989614, Int.negSucc 59815, Int.ofNat 1065055, Int.negSucc 946294, Int.ofNat 104110, Int.ofNat 455166, Int.negSucc 408440,
    Int.ofNat 107372, Int.ofNat 86213, Int.negSucc 105135, Int.ofNat 48961, Int.negSucc 2964, Int.negSucc 12370, Int.ofNat 10103, Int.negSucc 4381,
    Int.ofNat 846, Int.ofNat 355, Int.negSucc 446, Int.ofNat 265, Int.negSucc 117, Int.ofNat 42, Int.negSucc 13, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 61126742993, Int.negSucc 121435990793, Int.ofNat 119130061617, Int.negSucc 114580939942, Int.ofNat 104862890371, Int.negSucc 86904763678, Int.ofNat 61591087758, Int.negSucc 34918966921,
    Int.ofNat 14082721297, Int.negSucc 2453701473, Int.negSucc 1558267474, Int.ofNat 1695488067, Int.negSucc 850046041, Int.ofNat 231140334, Int.negSucc 4284221, Int.negSucc 9102397,
    Int.negSucc 11943082, Int.ofNat 5410568, Int.ofNat 6638495, Int.negSucc 4816075, Int.negSucc 697427, Int.ofNat 201072, Int.ofNat 2494575, Int.negSucc 2325113,
    Int.negSucc 85515, Int.ofNat 1452277, Int.negSucc 1106289, Int.ofNat 908942, Int.negSucc 1529913, Int.ofNat 1783641, Int.negSucc 634875, Int.negSucc 836298,
    Int.ofNat 1082866, Int.negSucc 935681, Int.ofNat 1292267, Int.negSucc 997581, Int.negSucc 253959, Int.ofNat 1054857, Int.negSucc 973485, Int.ofNat 683378,
    Int.negSucc 265162, Int.negSucc 419410, Int.ofNat 848924, Int.negSucc 568624, Int.negSucc 60852, Int.ofNat 405636, Int.negSucc 312130, Int.ofNat 61111,
    Int.ofNat 86537, Int.negSucc 92623, Int.ofNat 41115, Int.negSucc 968, Int.negSucc 12005, Int.ofNat 9552, Int.negSucc 4140, Int.ofNat 794,
    Int.ofNat 356, Int.negSucc 446, Int.ofNat 269, Int.negSucc 120, Int.ofNat 44, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9652762164, Int.ofNat 18793113811, Int.negSucc 17276019978, Int.ofNat 14804450955, Int.negSucc 11506898258, Int.ofNat 7744334154, Int.negSucc 4172180006, Int.ofNat 1488964497,
    Int.negSucc 21649822, Int.negSucc 433561837, Int.ofNat 363109001, Int.negSucc 174834496, Int.ofNat 48580530, Int.negSucc 1917578, Int.negSucc 2589145, Int.negSucc 813842,
    Int.negSucc 342742, Int.ofNat 2521271, Int.negSucc 1881322, Int.ofNat 308563, Int.negSucc 48900, Int.ofNat 235506, Int.ofNat 244060, Int.negSucc 1092496,
    Int.ofNat 1500974, Int.negSucc 1265469, Int.ofNat 911496, Int.negSucc 639185, Int.ofNat 201093, Int.ofNat 502821, Int.negSucc 1123609, Int.ofNat 1162608,
    Int.negSucc 800340, Int.ofNat 476297, Int.negSucc 2673, Int.negSucc 669017, Int.ofNat 962817, Int.negSucc 682130, Int.ofNat 226984, Int.ofNat 181956,
    Int.negSucc 520521, Int.ofNat 586410, Int.negSucc 265872, Int.negSucc 162085, Int.ofNat 337957, Int.negSucc 219758, Int.ofNat 20764, Int.ofNat 83533,
    Int.negSucc 78390, Int.ofNat 32448, Int.ofNat 1184, Int.negSucc 11449, Int.ofNat 8770, Int.negSucc 3763, Int.ofNat 695, Int.ofNat 360,
    Int.negSucc 438, Int.ofNat 265, Int.negSucc 120, Int.ofNat 45, Int.negSucc 14, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 887950329, Int.negSucc 1694760977, Int.ofNat 1464117845, Int.negSucc 1121086993, Int.ofNat 725799079, Int.negSucc 354661358, Int.ofNat 79623366, Int.ofNat 64443899,
    Int.negSucc 96180181, Int.ofNat 68893566, Int.negSucc 31967717, Int.ofNat 8653193, Int.ofNat 24135, Int.negSucc 1021079, Int.ofNat 341370, Int.negSucc 287723,
    Int.ofNat 382771, Int.ofNat 994, Int.negSucc 566369, Int.ofNat 803509, Int.negSucc 871097, Int.ofNat 982046, Int.negSucc 1041450, Int.ofNat 885640,
    Int.negSucc 499548, Int.ofNat 60112, Int.ofNat 317609, Int.negSucc 643403, Int.ofNat 876011, Int.negSucc 911828, Int.ofNat 662532, Int.negSucc 221062,
    Int.negSucc 182521, Int.ofNat 490451, Int.negSucc 695190, Int.ofNat 629959, Int.negSucc 275449, Int.negSucc 118496, Int.ofNat 368121, Int.negSucc 447464,
    Int.ofNat 331407, Int.negSucc 52963, Int.negSucc 202533, Int.ofNat 259886, Int.negSucc 138187, Int.negSucc 10238, Int.ofNat 76875, Int.negSucc 63360,
    Int.ofNat 23745, Int.ofNat 3190, Int.negSucc 10684, Int.ofNat 7808, Int.negSucc 3284, Int.ofNat 563, Int.ofNat 365, Int.negSucc 422,
    Int.ofNat 256, Int.negSucc 117, Int.ofNat 44, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 46866846, Int.ofNat 86267974, Int.negSucc 65927690, Int.ofNat 38185701, Int.negSucc 10617137, Int.negSucc 9688206, Int.ofNat 18805364, Int.negSucc 17868257,
    Int.ofNat 11698328, Int.negSucc 5457506, Int.ofNat 1683643, Int.negSucc 341966, Int.ofNat 256690, Int.negSucc 483118, Int.ofNat 615147, Int.negSucc 689258,
    Int.ofNat 798325, Int.negSucc 872990, Int.ofNat 839175, Int.negSucc 695936, Int.ofNat 518283, Int.negSucc 286236, Int.ofNat 2647, Int.ofNat 298272,
    Int.negSucc 548787, Int.ofNat 685796, Int.negSucc 704874, Int.ofNat 599370, Int.negSucc 372178, Int.ofNat 60583, Int.ofNat 257922, Int.negSucc 473075,
    Int.ofNat 533739, Int.negSucc 455829, Int.ofNat 243518, Int.ofNat 50537, Int.negSucc 284610, Int.ofNat 361499, Int.negSucc 292437, Int.ofNat 125472,
    Int.ofNat 71229, Int.negSucc 194967, Int.ofNat 181056, Int.negSucc 72299, Int.negSucc 30394, Int.ofNat 66990, Int.negSucc 48524, Int.ofNat 15708,
    Int.ofNat 4798, Int.negSucc 9710, Int.ofNat 6725, Int.negSucc 2743, Int.ofNat 411, Int.ofNat 368, Int.negSucc 399, Int.ofNat 241,
    Int.negSucc 111, Int.ofNat 42, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 389850, Int.ofNat 1181645, Int.negSucc 2191840, Int.ofNat 3348832, Int.negSucc 4098275, Int.ofNat 4104256, Int.negSucc 3393315, Int.ofNat 2357278,
    Int.negSucc 1444058, Int.ofNat 907546, Int.negSucc 707146, Int.ofNat 682022, Int.negSucc 683262, Int.ofNat 651209, Int.negSucc 580764, Int.ofNat 484665,
    Int.negSucc 358499, Int.ofNat 194394, Int.negSucc 7665, Int.negSucc 179274, Int.ofNat 346093, Int.negSucc 480807, Int.ofNat 557604, Int.negSucc 558238,
    Int.ofNat 472924, Int.negSucc 314170, Int.ofNat 109504, Int.ofNat 109726, Int.negSucc 298826, Int.ofNat 414028, Int.negSucc 422519, Int.ofNat 321737,
    Int.negSucc 149639, Int.negSucc 46016, Int.ofNat 213291, Int.negSucc 290493, Int.ofNat 251456, Int.negSucc 131401, Int.negSucc 10763, Int.ofNat 121349,
    Int.negSucc 157263, Int.ofNat 110437, Int.negSucc 24373, Int.negSucc 40079, Int.ofNat 54919, Int.negSucc 34814, Int.ofNat 8870, Int.ofNat 5846,
    Int.negSucc 8557, Int.ofNat 5589, Int.negSucc 2184, Int.ofNat 256, Int.ofNat 367, Int.negSucc 370, Int.ofNat 222, Int.negSucc 103,
    Int.ofNat 39, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 593511, Int.negSucc 1185936, Int.ofNat 1170130, Int.negSucc 1119375, Int.ofNat 1014037, Int.negSucc 860922, Int.ofNat 687283, Int.negSucc 531549,
    Int.ofNat 413344, Int.negSucc 328060, Int.ofNat 255179, Int.negSucc 176732, Int.ofNat 86630, Int.ofNat 13983, Int.negSucc 117593, Int.ofNat 219846,
    Int.negSucc 312610, Int.ofNat 387367, Int.negSucc 432096, Int.ofNat 438894, Int.negSucc 403531, Int.ofNat 324549, Int.negSucc 207044, Int.ofNat 63419,
    Int.ofNat 86340, Int.negSucc 217506, Int.ofNat 307734, Int.negSucc 338714, Int.ofNat 301895, Int.negSucc 204031, Int.ofNat 67160, Int.ofNat 72666,
    Int.negSucc 178786, Int.ofNat 226041, Int.negSucc 202293, Int.ofNat 118144, Int.negSucc 10617, Int.negSucc 77896, Int.ofNat 119944, Int.negSucc 107424,
    Int.ofNat 54316, Int.ofNat 5987, Int.negSucc 41135, Int.ofNat 42030, Int.negSucc 22976, Int.ofNat 3544, Int.ofNat 6278, Int.negSucc 7281,
    Int.ofNat 4466, Int.negSucc 1646, Int.ofNat 112, Int.ofNat 358, Int.negSucc 336, Int.ofNat 199, Int.negSucc 92, Int.ofNat 36,
    Int.negSucc 12, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc2_p8 : List (List Int) := [
  [
    Int.negSucc 39565, Int.ofNat 73838, Int.negSucc 57040, Int.ofNat 30034, Int.ofNat 6404, Int.negSucc 48298, Int.ofNat 92542, Int.negSucc 135639,
    Int.ofNat 177183, Int.negSucc 217065, Int.ofNat 255289, Int.negSucc 290004, Int.ofNat 317942, Int.negSucc 335574, Int.ofNat 338811, Int.negSucc 325009,
    Int.ofNat 291165, Int.negSucc 236880, Int.ofNat 163158, Int.negSucc 74842, Int.negSucc 20982, Int.ofNat 114592, Int.negSucc 194068, Int.ofNat 247900,
    Int.negSucc 266197, Int.ofNat 244424, Int.negSucc 184684, Int.ofNat 96233, Int.ofNat 4169, Int.negSucc 95873, Int.ofNat 158553, Int.negSucc 178087,
    Int.ofNat 152317, Int.negSucc 90892, Int.ofNat 13365, Int.ofNat 54522, Int.negSucc 91614, Int.ofNat 90906, Int.negSucc 59717, Int.ofNat 15336,
    Int.ofNat 21361, Int.negSucc 36232, Int.ofNat 29690, Int.negSucc 13474, Int.negSucc 184, Int.ofNat 6142, Int.negSucc 5957, Int.ofNat 3416,
    Int.negSucc 1161, Int.negSucc 8, Int.ofNat 341, Int.negSucc 298, Int.ofNat 174, Int.negSucc 81, Int.ofNat 31, Int.negSucc 10,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 127801, Int.ofNat 256511, Int.negSucc 258190, Int.ofNat 261021, Int.negSucc 263428, Int.ofNat 265109, Int.negSucc 264391, Int.ofNat 260636,
    Int.negSucc 252572, Int.ofNat 239239, Int.negSucc 219706, Int.ofNat 192729, Int.negSucc 158185, Int.ofNat 115484, Int.negSucc 66137, Int.ofNat 11237,
    Int.ofNat 45655, Int.negSucc 101132, Int.ofNat 149848, Int.negSucc 186800, Int.ofNat 206844, Int.negSucc 206126, Int.ofNat 182952, Int.negSucc 138561,
    Int.ofNat 77859, Int.negSucc 9152, Int.negSucc 56887, Int.ofNat 108886, Int.negSucc 137211, Int.ofNat 136669, Int.negSucc 108231, Int.ofNat 59794,
    Int.negSucc 4395, Int.negSucc 43442, Int.ofNat 71427, Int.negSucc 73818, Int.ofNat 54065, Int.negSucc 22723, Int.negSucc 7332, Int.ofNat 25628,
    Int.negSucc 28192, Int.ofNat 18989, Int.negSucc 6456, Int.negSucc 2435, Int.ofNat 5558, Int.negSucc 4665, Int.ofNat 2486, Int.negSucc 750,
    Int.negSucc 100, Int.ofNat 316, Int.negSucc 258, Int.ofNat 148, Int.negSucc 69, Int.ofNat 27, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 46448, Int.negSucc 91838, Int.ofNat 87839, Int.negSucc 81576, Int.ofNat 72172, Int.negSucc 60181, Int.ofNat 44878, Int.negSucc 26808,
    Int.ofNat 5661, Int.ofNat 17886, Int.negSucc 43455, Int.ofNat 70033, Int.negSucc 96305, Int.ofNat 120770, Int.negSucc 141229, Int.ofNat 155853,
    Int.negSucc 162180, Int.ofNat 158737, Int.negSucc 144077, Int.ofNat 118317, Int.negSucc 82551, Int.ofNat 39610, Int.ofNat 6217, Int.negSucc 49589,
    Int.ofNat 84608, Int.negSucc 106095, Int.ofNat 110537, Int.negSucc 97180, Int.ofNat 68690, Int.negSucc 30928, Int.negSucc 8010, Int.ofNat 39630,
    Int.negSucc 57382, Int.ofNat 58457, Int.negSucc 44705, Int.ofNat 22278, Int.ofNat 639, Int.negSucc 16954, Int.ofNat 22990, Int.negSucc 19431,
    Int.ofNat 10572, Int.negSucc 1772, Int.negSucc 3466, Int.ofNat 4686, Int.negSucc 3478, Int.ofNat 1705, Int.negSucc 426, Int.negSucc 160,
    Int.ofNat 284, Int.negSucc 217, Int.ofNat 123, Int.negSucc 57, Int.ofNat 22, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 46964, Int.negSucc 94729, Int.ofNat 96594, Int.negSucc 99897, Int.ofNat 104005, Int.negSucc 109030, Int.ofNat 114282, Int.negSucc 119511,
    Int.ofNat 124007, Int.negSucc 127110, Int.ofNat 128160, Int.negSucc 126174, Int.ofNat 120691, Int.negSucc 110715, Int.ofNat 96253, Int.negSucc 76833,
    Int.ofNat 53291, Int.negSucc 26264, Int.negSucc 2343, Int.ofNat 30557, Int.negSucc 55663, Int.ofNat 74990, Int.negSucc 86104, Int.ofNat 87281,
    Int.negSucc 78085, Int.ofNat 59550, Int.negSucc 34390, Int.ofNat 6641, Int.ofNat 18945, Int.negSucc 37882, Int.ofNat 46999, Int.negSucc 45321,
    Int.ofNat 34434, Int.negSucc 18089, Int.ofNat 1197, Int.ofNat 11690, Int.negSucc 17861, Int.ofNat 17144, Int.negSucc 11634, Int.ofNat 4613,
    Int.ofNat 945, Int.negSucc 3610, Int.ofNat 3693, Int.negSucc 2454, Int.ofNat 1086, Int.negSucc 188, Int.negSucc 191, Int.ofNat 247,
    Int.negSucc 179, Int.ofNat 99, Int.negSucc 46, Int.ofNat 18, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44269, Int.ofNat 88406, Int.negSucc 87307, Int.ofNat 85821, Int.negSucc 83188, Int.ofNat 79819, Int.negSucc 75000, Int.ofNat 68960,
    Int.negSucc 61166, Int.ofNat 51713, Int.negSucc 40415, Int.ofNat 27356, Int.negSucc 12866, Int.negSucc 2806, Int.ofNat 18728, Int.negSucc 34329,
    Int.ofNat 48199, Int.negSucc 59475, Int.ofNat 66712, Int.negSucc 69128, Int.ofNat 65963, Int.negSucc 57203, Int.ofNat 43461, Int.negSucc 26060,
    Int.ofNat 7075, Int.ofNat 11079, Int.negSucc 25865, Int.ofNat 35193, Int.negSucc 37864, Int.ofNat 33891, Int.negSucc 24622, Int.ofNat 12473,
    Int.negSucc 365, Int.negSucc 9023, Int.ofNat 13978, Int.negSucc 14204, Int.ofNat 10790, Int.negSucc 5679, Int.ofNat 896, Int.ofNat 2179,
    Int.negSucc 3202, Int.ofNat 2718, Int.negSucc 1622, Int.ofNat 625, Int.negSucc 28, Int.negSucc 197, Int.ofNat 207, Int.negSucc 143,
    Int.ofNat 78, Int.negSucc 36, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 361, Int.ofNat 1202, Int.negSucc 2520, Int.ofNat 4773, Int.negSucc 7840, Int.ofNat 11751, Int.negSucc 16380, Int.ofNat 21630,
    Int.negSucc 27353, Int.ofNat 33269, Int.negSucc 39169, Int.ofNat 44574, Int.negSucc 49204, Int.ofNat 52436, Int.negSucc 53971, Int.ofNat 53222,
    Int.negSucc 50021, Int.ofNat 44100, Int.negSucc 35662, Int.ofNat 25035, Int.negSucc 12975, Int.ofNat 468, Int.ofNat 11279, Int.negSucc 20999,
    Int.ofNat 27583, Int.negSucc 30253, Int.ofNat 28792, Int.negSucc 23619, Int.ofNat 15794, Int.negSucc 6840, Int.negSucc 1549, Int.ofNat 7887,
    Int.negSucc 11246, Int.ofNat 11467, Int.negSucc 9165, Int.ofNat 5498, Int.negSucc 1757, Int.negSucc 1040, Int.ofNat 2429, Int.negSucc 2532,
    Int.ofNat 1860, Int.negSucc 989, Int.ofNat 305, Int.ofNat 66, Int.negSucc 185, Int.ofNat 168, Int.negSucc 111, Int.ofNat 59,
    Int.negSucc 27, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20631, Int.negSucc 41492, Int.ofNat 41665, Int.negSucc 42226, Int.ofNat 42647, Int.negSucc 43248, Int.ofNat 43540, Int.negSucc 43676,
    Int.ofNat 43266, Int.negSucc 42276, Int.ofNat 40482, Int.negSucc 37694, Int.ofNat 33920, Int.negSucc 28920, Int.ofNat 22976, Int.negSucc 15959,
    Int.ofNat 8421, Int.negSucc 491, Int.negSucc 7103, Int.ofNat 13961, Int.negSucc 19387, Int.ofNat 22914, Int.negSucc 24171, Int.ofNat 23002,
    Int.negSucc 19611, Int.ofNat 14440, Int.negSucc 8260, Int.ofNat 1975, Int.ofNat 3489, Int.negSucc 7374, Int.ofNat 9253, Int.negSucc 9111,
    Int.ofNat 7352, Int.negSucc 4672, Int.ofNat 1864, Int.ofNat 399, Int.negSucc 1741, Int.ofNat 2129, Int.negSucc 1814, Int.ofNat 1172,
    Int.negSucc 539, Int.ofNat 101, Int.ofNat 111, Int.negSucc 161, Int.ofNat 132, Int.negSucc 83, Int.ofNat 44, Int.negSucc 20,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11803, Int.ofNat 23522, Int.negSucc 23079, Int.ofNat 22440, Int.negSucc 21404, Int.ofNat 20104, Int.negSucc 18349, Int.ofNat 16247,
    Int.negSucc 13655, Int.ofNat 10669, Int.negSucc 7240, Int.ofNat 3477, Int.ofNat 537, Int.negSucc 4654, Int.ofNat 8649, Int.negSucc 12326,
    Int.ofNat 15372, Int.negSucc 17584, Int.ofNat 18685, Int.negSucc 18562, Int.ofNat 17138, Int.negSucc 14512, Int.ofNat 10912, Int.negSucc 6697,
    Int.ofNat 2341, Int.ofNat 1662, Int.negSucc 4847, Int.ofNat 6873, Int.negSucc 7593, Int.ofNat 7075, Int.negSucc 5601, Int.ofNat 3596,
    Int.negSucc 1535, Int.negSucc 173, Int.ofNat 1275, Int.negSucc 1713, Int.ofNat 1606, Int.negSucc 1178, Int.ofNat 667, Int.negSucc 245,
    Int.negSucc 14, Int.ofNat 122, Int.negSucc 132, Int.ofNat 100, Int.negSucc 61, Int.ofNat 31, Int.negSucc 14, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc2_p9 : List (List Int) := [
  [
    Int.negSucc 1531, Int.ofNat 3235, Int.negSucc 3542, Int.ofNat 4176, Int.negSucc 4937, Int.ofNat 5972, Int.negSucc 7109, Int.ofNat 8418,
    Int.negSucc 9771, Int.ofNat 11136, Int.negSucc 12438, Int.ofNat 13541, Int.negSucc 14425, Int.ofNat 14877, Int.negSucc 14935, Int.ofNat 14382,
    Int.negSucc 13313, Int.ofNat 11602, Int.negSucc 9411, Int.ofNat 6774, Int.negSucc 3919, Int.ofNat 1039, Int.ofNat 1614, Int.negSucc 3795,
    Int.ofNat 5323, Int.negSucc 6064, Int.ofNat 6013, Int.negSucc 5261, Int.ofNat 4003, Int.negSucc 2498, Int.ofNat 1019, Int.ofNat 200,
    Int.negSucc 1012, Int.ofNat 1375, Int.negSucc 1351, Int.ofNat 1070, Int.negSucc 686, Int.ofNat 328, Int.negSucc 70, Int.negSucc 68,
    Int.ofNat 113, Int.negSucc 103, Int.ofNat 73, Int.negSucc 43, Int.ofNat 22, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5827, Int.negSucc 11744, Int.ofNat 11757, Int.negSucc 11927, Int.ofNat 12002, Int.negSucc 12169, Int.ofNat 12208, Int.negSucc 12237,
    Int.ofNat 12093, Int.negSucc 11816, Int.ofNat 11325, Int.negSucc 10585, Int.ofNat 9617, Int.negSucc 8338, Int.ofNat 6870, Int.negSucc 5131,
    Int.ofNat 3319, Int.negSucc 1400, Int.negSucc 406, Int.ofNat 2064, Int.negSucc 3404, Int.ofNat 4352, Int.negSucc 4843, Int.ofNat 4847,
    Int.negSucc 4415, Int.ofNat 3619, Int.negSucc 2599, Int.ofNat 1503, Int.negSucc 482, Int.negSucc 336, Int.ofNat 877, Int.negSucc 1122,
    Int.ofNat 1107, Int.negSucc 911, Int.ofNat 629, Int.negSucc 346, Int.ofNat 121, Int.ofNat 20, Int.negSucc 84, Int.ofNat 94,
    Int.negSucc 76, Int.ofNat 51, Int.negSucc 29, Int.ofNat 15, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3377, Int.ofNat 6746, Int.negSucc 6649, Int.ofNat 6528, Int.negSucc 6308, Int.ofNat 6044, Int.negSucc 5665, Int.ofNat 5215,
    Int.negSucc 4640, Int.ofNat 3975, Int.negSucc 3192, Int.ofNat 2321, Int.negSucc 1374, Int.ofNat 382, Int.ofNat 604, Int.negSucc 1549,
    Int.ofNat 2378, Int.negSucc 3055, Int.ofNat 3511, Int.negSucc 3726, Int.ofNat 3674, Int.negSucc 3370, Int.ofNat 2851, Int.negSucc 2174,
    Int.ofNat 1424, Int.negSucc 680, Int.ofNat 25, Int.ofNat 478, Int.negSucc 797, Int.ofNat 927, Int.negSucc 892, Int.ofNat 742,
    Int.negSucc 532, Int.ofNat 317, Int.negSucc 136, Int.ofNat 11, Int.ofNat 56, Int.negSucc 78, Int.ofNat 72, Int.negSucc 54,
    Int.ofNat 34, Int.negSucc 19, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 223, Int.negSucc 400, Int.ofNat 339, Int.negSucc 189, Int.ofNat 22, Int.ofNat 222, Int.negSucc 484, Int.ofNat 801,
    Int.negSucc 1133, Int.ofNat 1484, Int.negSucc 1837, Int.ofNat 2163, Int.negSucc 2467, Int.ofNat 2691, Int.negSucc 2860, Int.ofNat 2904,
    Int.negSucc 2863, Int.ofNat 2681, Int.negSucc 2402, Int.ofNat 2011, Int.negSucc 1553, Int.ofNat 1051, Int.negSucc 549, Int.ofNat 91,
    Int.ofNat 289, Int.negSucc 562, Int.ofNat 719, Int.negSucc 760, Int.ofNat 704, Int.negSucc 580, Int.ofNat 422, Int.negSucc 262,
    Int.ofNat 124, Int.negSucc 23, Int.negSucc 36, Int.ofNat 62, Int.negSucc 64, Int.ofNat 52, Int.negSucc 36, Int.ofNat 22,
    Int.negSucc 12, Int.ofNat 6, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1040, Int.negSucc 2119, Int.ofNat 2124, Int.negSucc 2199, Int.ofNat 2241, Int.negSucc 2334, Int.ofNat 2391, Int.negSucc 2472,
    Int.ofNat 2514, Int.negSucc 2543, Int.ofNat 2532, Int.negSucc 2471, Int.ofNat 2372, Int.negSucc 2198, Int.ofNat 1992, Int.negSucc 1708,
    Int.ofNat 1408, Int.negSucc 1055, Int.ofNat 710, Int.negSucc 360, Int.ofNat 48, Int.ofNat 218, Int.negSucc 422, Int.ofNat 551,
    Int.negSucc 610, Int.ofNat 598, Int.negSucc 533, Int.ofNat 431, Int.negSucc 313, Int.ofNat 197, Int.negSucc 97, Int.ofNat 22,
    Int.ofNat 25, Int.negSucc 49, Int.ofNat 53, Int.negSucc 47, Int.ofNat 35, Int.negSucc 23, Int.ofNat 14, Int.negSucc 7,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 872, Int.ofNat 1760, Int.negSucc 1744, Int.ofNat 1755, Int.negSucc 1734, Int.ofNat 1730, Int.negSucc 1692, Int.ofNat 1656,
    Int.negSucc 1585, Int.ofNat 1500, Int.negSucc 1383, Int.ofNat 1238, Int.negSucc 1072, Int.ofNat 874, Int.negSucc 670, Int.ofNat 444,
    Int.negSucc 235, Int.ofNat 26, Int.ofNat 146, Int.negSucc 292, Int.ofNat 392, Int.negSucc 448, Int.ofNat 460, Int.negSucc 431,
    Int.ofNat 375, Int.negSucc 297, Int.ofNat 214, Int.negSucc 133, Int.ofNat 64, Int.negSucc 12, Int.negSucc 21, Int.ofNat 39,
    Int.negSucc 44, Int.ofNat 40, Int.negSucc 32, Int.ofNat 23, Int.negSucc 14, Int.ofNat 8, Int.negSucc 4, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 351, Int.negSucc 701, Int.ofNat 689, Int.negSucc 675, Int.ofNat 650, Int.negSucc 620, Int.ofNat 578, Int.negSucc 529,
    Int.ofNat 467, Int.negSucc 398, Int.ofNat 316, Int.negSucc 229, Int.ofNat 135, Int.negSucc 40, Int.negSucc 52, Int.ofNat 137,
    Int.negSucc 209, Int.ofNat 266, Int.negSucc 301, Int.ofNat 314, Int.negSucc 306, Int.ofNat 278, Int.negSucc 235, Int.ofNat 183,
    Int.negSucc 129, Int.ofNat 78, Int.negSucc 34, Int.ofNat 0, Int.ofNat 21, Int.negSucc 33, Int.ofNat 36, Int.negSucc 33,
    Int.ofNat 27, Int.negSucc 20, Int.ofNat 14, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15, Int.ofNat 24, Int.negSucc 21, Int.ofNat 7, Int.ofNat 4, Int.negSucc 26, Int.ofNat 46, Int.negSucc 72,
    Int.ofNat 98, Int.negSucc 126, Int.ofNat 154, Int.negSucc 178, Int.ofNat 202, Int.negSucc 217, Int.ofNat 231, Int.negSucc 232,
    Int.ofNat 230, Int.negSucc 216, Int.ofNat 197, Int.negSucc 168, Int.ofNat 137, Int.negSucc 102, Int.ofNat 68, Int.negSucc 37,
    Int.ofNat 10, Int.ofNat 8, Int.negSucc 22, Int.ofNat 28, Int.negSucc 29, Int.ofNat 27, Int.negSucc 23, Int.ofNat 17,
    Int.negSucc 12, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_bxc2_M : List (List Int) := st_LHA_bxc2_p0 ++ st_LHA_bxc2_p1 ++ st_LHA_bxc2_p2 ++ st_LHA_bxc2_p3 ++ st_LHA_bxc2_p4 ++ st_LHA_bxc2_p5 ++ st_LHA_bxc2_p6 ++ st_LHA_bxc2_p7 ++ st_LHA_bxc2_p8 ++ st_LHA_bxc2_p9
def st_LHA_bxc2 : List (List Int) × Nat := (st_LHA_bxc2_M, 22152427109734892)
private def bx_LHA_2_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 116783001050628966515, Int.negSucc 145568892188244470653, Int.negSucc 40762876958008716734, Int.ofNat 171542771489299993295, Int.negSucc 164341696308579738084, Int.ofNat 66111173487187659496, Int.ofNat 20388508462758683965, Int.negSucc 39739286658148733552,
    Int.ofNat 10966008231485398447, Int.ofNat 19819867812865981298, Int.negSucc 28772001584034271774, Int.ofNat 21099409118591983008, Int.negSucc 10561174414737589661, Int.ofNat 4073732630084090801, Int.negSucc 1378665361804602424, Int.ofNat 417457688033607189,
    Int.negSucc 68025271917250826, Int.negSucc 19498169317683569, Int.ofNat 6969079062092579, Int.ofNat 7118747243770328, Int.negSucc 3424066071069290, Int.negSucc 2094320595044659, Int.ofNat 1748917453690247, Int.ofNat 542971383726270,
    Int.negSucc 908606906113056, Int.negSucc 86084420777625, Int.ofNat 479068901370768, Int.negSucc 44028522007985, Int.negSucc 260260106628922, Int.ofNat 77959652369092, Int.ofNat 152314431280777, Int.negSucc 72225001441800,
    Int.negSucc 99192296813285, Int.ofNat 48486834745849, Int.ofNat 69381827804884, Int.negSucc 24521644240505, Int.negSucc 48072106604833, Int.ofNat 9456903402594, Int.ofNat 30889734059716, Int.negSucc 3046244464401,
    Int.negSucc 17905115621851, Int.ofNat 1346919687825, Int.ofNat 9391698908600, Int.negSucc 1228209051812, Int.negSucc 4501700686478, Int.ofNat 1314873165078, Int.ofNat 1869651793796, Int.negSucc 1204096330119,
    Int.negSucc 440384177838, Int.ofNat 788942665218, Int.negSucc 205700675849, Int.negSucc 242483952026, Int.ofNat 230100489805, Int.negSucc 49322926065, Int.negSucc 42984143923, Int.ofNat 40785758704,
    Int.negSucc 17420206435, Int.ofNat 2966330690, Int.ofNat 1986036952, Int.negSucc 1688374703, Int.ofNat 615198532, Int.negSucc 170912136, Int.negSucc 5454927, Int.ofNat 24306237,
    Int.negSucc 12009484, Int.ofNat 5193610, Int.negSucc 1529464, Int.ofNat 373546, Int.negSucc 102174, Int.ofNat 13469, Int.negSucc 4219, Int.ofNat 245,
    Int.negSucc 111, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 145568892188244470653, Int.ofNat 140870610749894926169, Int.ofNat 170296103807598386614, Int.negSucc 368967082971672348949, Int.ofNat 317471771433597379791, Int.negSucc 113925546750816162054, Int.negSucc 49940635835236183693, Int.ofNat 79045202518687303048,
    Int.negSucc 18250908434520594403, Int.negSucc 41893290366785948519, Int.ofNat 57647482789846403332, Int.negSucc 41381846895431118633, Int.ofNat 20408740055430835703, Int.negSucc 7788706154157543190, Int.ofNat 2623831071836780555, Int.negSucc 790166077185412911,
    Int.ofNat 122036742094464914, Int.ofNat 41325636725385319, Int.negSucc 13229171026381994, Int.negSucc 14506841403980996, Int.ofNat 6614074488132127, Int.ofNat 4315637830828111, Int.negSucc 3434343538825053, Int.negSucc 1152190367007919,
    Int.ofNat 1814185652692877, Int.ofNat 194046201159252, Int.negSucc 958648563382485, Int.ofNat 80855404619328, Int.ofNat 512915161548458, Int.negSucc 144204433031965, Int.negSucc 304613375246091, Int.ofNat 132364563308009,
    Int.ofNat 208280872665821, Int.negSucc 92527251645836, Int.negSucc 147462205142595, Int.ofNat 53299515487151, Int.ofNat 98058264086718, Int.negSucc 27833860267431, Int.negSucc 59787867604394, Int.ofNat 14951733561399,
    Int.ofNat 33791069030802, Int.negSucc 8918247619936, Int.negSucc 17962870997340, Int.ofNat 5866856602991, Int.ofNat 8977110648612, Int.negSucc 4155617438723, Int.negSucc 3949928583210, Int.ofNat 2977168884641,
    Int.ofNat 1063426115130, Int.negSucc 1753870677491, Int.ofNat 312562774714, Int.ofNat 527563273367, Int.negSucc 421764498723, Int.ofNat 94122950894, Int.ofNat 75367231655, Int.negSucc 84642909761,
    Int.ofNat 36468193092, Int.negSucc 4024293351, Int.negSucc 3699126836, Int.ofNat 3104566758, Int.negSucc 1431990753, Int.ofNat 264882977, Int.ofNat 6911373, Int.negSucc 42244621,
    Int.ofNat 27439346, Int.negSucc 9425718, Int.ofNat 3027581, Int.negSucc 833116, Int.ofNat 151171, Int.negSucc 43234, Int.ofNat 3897, Int.negSucc 1421,
    Int.ofNat 45, Int.negSucc 29, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 40762876958008716734, Int.ofNat 170296103807598386614, Int.negSucc 336444600776801071027, Int.ofNat 392144098853932984315, Int.negSucc 264923008561945429444, Int.ofNat 58739865520608606295, Int.ofNat 72938808470434612114, Int.negSucc 74951469401909525778,
    Int.ofNat 6814704852286640449, Int.ofNat 48072890206217184568, Int.negSucc 57492858820933060560, Int.ofNat 38813477988600732596, Int.negSucc 18322920434369048036, Int.ofNat 6779395338353254284, Int.negSucc 2257435003825481258, Int.ofNat 668129087417726669,
    Int.negSucc 84082311715076763, Int.negSucc 46953157054240487, Int.ofNat 10836353783664809, Int.ofNat 15281875830409821, Int.negSucc 5907008180398126, Int.negSucc 4667137286611089, Int.ofNat 3249297262024312, Int.ofNat 1314139688822886,
    Int.negSucc 1761120621885814, Int.negSucc 283082210198265, Int.ofNat 953784310566924, Int.negSucc 33554683833342, Int.negSucc 528558064602533, Int.ofNat 127728665538372, Int.ofNat 313847829106220, Int.negSucc 127905027144507,
    Int.negSucc 205412462843878, Int.ofNat 86193576224777, Int.ofNat 143052678172504, Int.negSucc 42028417931601, Int.negSucc 98397918091738, Int.ofNat 14647695137862, Int.ofNat 62905404799138, Int.negSucc 3693029015080,
    Int.negSucc 36406980773236, Int.ofNat 1431548155453, Int.ofNat 19135424108223, Int.negSucc 1829906902556, Int.negSucc 9231184873905, Int.ofNat 2342478791672, Int.ofNat 3894364159839, Int.negSucc 2301525538997,
    Int.negSucc 979331679887, Int.ofNat 1562561588795, Int.negSucc 365772672681, Int.negSucc 499366478042, Int.ofNat 451865588794, Int.negSucc 89266008161, Int.negSucc 89278766747, Int.ofNat 80864262162,
    Int.negSucc 33400794721, Int.ofNat 5227971557, Int.ofNat 4094985286, Int.negSucc 3338323372, Int.ofNat 1183069001, Int.negSucc 318235714, Int.negSucc 15863525, Int.ofNat 48938316,
    Int.negSucc 23506173, Int.ofNat 10011656, Int.negSucc 2928738, Int.ofNat 704160, Int.negSucc 192733, Int.ofNat 24804, Int.negSucc 7842, Int.ofNat 436,
    Int.negSucc 203, Int.ofNat 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 171542771489299993295, Int.negSucc 368967082971672348949, Int.ofNat 392144098853932984315, Int.negSucc 321286021495101921227, Int.ofNat 150769654766935190781, Int.ofNat 21219180062135854569, Int.negSucc 94504414142742227717, Int.ofNat 60152601484930739715,
    Int.ofNat 12505181467511083183, Int.negSucc 56183860071945882077, Int.ofNat 55795600346323112937, Int.negSucc 34260039916055843629, Int.ofNat 15069726280389589318, Int.negSucc 5317093010996994455, Int.ofNat 1750793035988848038, Int.negSucc 500385718237358978,
    Int.ofNat 32651461535469019, Int.ofNat 52492538548766681, Int.negSucc 6314167372531959, Int.negSucc 16269300558092884, Int.ofNat 4619173176430036, Int.ofNat 5187666920582629, Int.negSucc 2890591086512873, Int.negSucc 1587878878652278,
    Int.ofNat 1681083827774448, Int.ofNat 411238595755472, Int.negSucc 939454138277491, Int.negSucc 28947734282112, Int.ofNat 524435400789295, Int.negSucc 86107474845154, Int.negSucc 321655621424950, Int.ofNat 98863899311228,
    Int.ofNat 221662035376402, Int.negSucc 71408152190298, Int.negSucc 155004675387088, Int.ofNat 39502338557765, Int.ofNat 101206937035022, Int.negSucc 19114761732789, Int.negSucc 60753168875601, Int.ofNat 9858790711534,
    Int.ofNat 34047297889328, Int.negSucc 6208862015962, Int.negSucc 18118178381054, Int.ofNat 4547479441032, Int.ofNat 9166764543805, Int.negSucc 3572259703890, Int.negSucc 4151841814978, Int.ofNat 2769777572312,
    Int.ofNat 1224429745455, Int.negSucc 1728827452707, Int.ofNat 230085652040, Int.ofNat 559627518915, Int.negSucc 405991403727, Int.ofNat 73702409176, Int.ofNat 81668352778, Int.negSucc 82610983505,
    Int.ofNat 33766896999, Int.negSucc 2708651947, Int.negSucc 3994516316, Int.ofNat 3005857732, Int.negSucc 1331321164, Int.ofNat 225573714, Int.ofNat 18755697, Int.negSucc 42487245,
    Int.ofNat 26222888, Int.negSucc 8792566, Int.ofNat 2745536, Int.negSucc 751444, Int.ofNat 131190, Int.negSucc 37874, Int.ofNat 3201, Int.negSucc 1205,
    Int.ofNat 33, Int.negSucc 24, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 164341696308579738084, Int.ofNat 317471771433597379791, Int.negSucc 264923008561945429444, Int.ofNat 150769654766935190781, Int.negSucc 8044107394017097596, Int.negSucc 88424575825197844804, Int.ofNat 92405519181832054687, Int.negSucc 29090214140372392535,
    Int.negSucc 36811468231542092722, Int.ofNat 62503029832487861152, Int.negSucc 50915712774166049025, Int.ofNat 27706421425164317063, Int.negSucc 11087183708104335743, Int.ofNat 3705795358876160142, Int.negSucc 1225283441091273655, Int.ofNat 324500772527050865,
    Int.ofNat 19582361432321798, Int.negSucc 53829444508593601, Int.negSucc 623952734145118, Int.ofNat 17008192759193294, Int.negSucc 2688463058596798, Int.negSucc 5739960752745791, Int.ofNat 2325359198492279, Int.ofNat 1910445112425580,
    Int.negSucc 1511230937584846, Int.negSucc 597546766124498, Int.ofNat 902993580177972, Int.ofNat 129099709396300, Int.negSucc 534682322520002, Int.ofNat 40202008067933, Int.ofNat 332344966521858, Int.negSucc 75325899066957,
    Int.negSucc 221375467672146, Int.ofNat 51951147973550, Int.ofNat 152838897944392, Int.negSucc 20067422581135, Int.negSucc 103282676449285, Int.ofNat 1515794658622, Int.ofNat 65192790518426, Int.ofNat 3599314582222,
    Int.negSucc 37612054727799, Int.negSucc 2385437913111, Int.ofNat 19903734212294, Int.ofNat 73693766619, Int.negSucc 9784803451968, Int.ofNat 1454571701086, Int.ofNat 4307975286548, Int.negSucc 1958359269182,
    Int.negSucc 1260494493951, Int.ofNat 1501683378994, Int.negSucc 228465374383, Int.negSucc 536782775441, Int.ofNat 423831447847, Int.negSucc 61662625717, Int.negSucc 97962844119, Int.ofNat 78251455483,
    Int.negSucc 29120312673, Int.ofNat 3240528751, Int.ofNat 4390563373, Int.negSucc 3202906669, Int.ofNat 1044054800, Int.negSucc 251838491, Int.negSucc 28834217, Int.ofNat 49293897,
    Int.negSucc 21926735, Int.ofNat 8928086, Int.negSucc 2563232, Int.ofNat 587100, Int.negSucc 161252, Int.ofNat 19239, Int.negSucc 6271, Int.ofNat 302,
    Int.negSucc 154, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 66111173487187659496, Int.negSucc 113925546750816162054, Int.ofNat 58739865520608606295, Int.ofNat 21219180062135854569, Int.negSucc 88424575825197844804, Int.ofNat 101578881322815176397, Int.negSucc 54948173019525259538, Int.negSucc 13685677036997344519,
    Int.ofNat 58301803453941210027, Int.negSucc 62452413202000973767, Int.ofNat 41876956983393695302, Int.negSucc 19776938437487947889, Int.ofNat 7069517591626870344, Int.negSucc 2282662159608359967, Int.ofNat 784708868460531102, Int.negSucc 168421504231066857,
    Int.negSucc 61931092723442097, Int.ofNat 47738111686068583, Int.ofNat 9427529798087350, Int.negSucc 16703934310609027, Int.ofNat 69542474042219, Int.ofNat 6142680683837692, Int.negSucc 1499608201936260, Int.negSucc 2255111945796126,
    Int.ofNat 1263085181349434, Int.ofNat 797514518597523, Int.negSucc 827662372812752, Int.negSucc 241936756904034, Int.ofNat 511735729170957, Int.ofNat 33482496057171, Int.negSucc 337059342376268, Int.ofNat 27416101350711,
    Int.ofNat 237571666256465, Int.negSucc 26048835145869, Int.negSucc 163477448393521, Int.ofNat 10231301484202, Int.ofNat 103605072283884, Int.negSucc 901197736279, Int.negSucc 60533850988906, Int.negSucc 685295980386,
    Int.ofNat 33448822639795, Int.negSucc 597565534002, Int.negSucc 17883975363937, Int.ofNat 1785755007147, Int.ofNat 9292298901483, Int.negSucc 2319568260466, Int.negSucc 4448618421088, Int.ofNat 2295865250568,
    Int.ofNat 1512766632803, Int.negSucc 1644580177640, Int.ofNat 67008359686, Int.ofNat 610788053992, Int.negSucc 369443699903, Int.ofNat 34321707895, Int.ofNat 92032358793, Int.negSucc 77604253946,
    Int.ofNat 28408973661, Int.negSucc 357011523, Int.negSucc 4438891173, Int.ofNat 2778975794, Int.negSucc 1134583286, Int.ofNat 155220336, Int.ofNat 38183593, Int.negSucc 42048675,
    Int.ofNat 23700025, Int.negSucc 7600966, Int.ofNat 2240021, Int.negSucc 608042, Int.ofNat 97786, Int.negSucc 28890, Int.ofNat 2119, Int.negSucc 861,
    Int.ofNat 16, Int.negSucc 16, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 20388508462758683965, Int.negSucc 49940635835236183693, Int.ofNat 72938808470434612114, Int.negSucc 94504414142742227717, Int.ofNat 92405519181832054687, Int.negSucc 54948173019525259538, Int.negSucc 3648279451345046075, Int.ofNat 51802626197817942868,
    Int.negSucc 67290678334669361003, Int.ofNat 53378115126628130749, Int.negSucc 29577975391909536086, Int.ofNat 11884858065270305719, Int.negSucc 3797901925654507441, Int.ofNat 1288561234581414280, Int.negSucc 470197492742240402, Int.ofNat 42287452132393132,
    Int.ofNat 87132241406426623, Int.negSucc 32841614355202587, Int.negSucc 18524521066555565, Int.ofNat 14545564516023523, Int.ofNat 3023190690014880, Int.negSucc 6113568056550191, Int.ofNat 416769964484593, Int.ofNat 2511030630531166,
    Int.negSucc 875267090836169, Int.negSucc 1015696276956935, Int.ofNat 703099104119980, Int.ofNat 377136394948838, Int.negSucc 485500313062643, Int.negSucc 106141969785036, Int.ofNat 331333900737448, Int.ofNat 17356521680257,
    Int.negSucc 229729363999737, Int.negSucc 8813869397659, Int.ofNat 158174212154696, Int.ofNat 18087223229922, Int.negSucc 104828856896574, Int.negSucc 20665140918781, Int.ofNat 65221198644202, Int.ofNat 15648375303850,
    Int.negSucc 37601088422001, Int.negSucc 8645535230639, Int.ofNat 20187462848145, Int.ofNat 3233725657947, Int.negSucc 10251317459652, Int.negSucc 72196890310, Int.ofNat 4809652842095, Int.negSucc 1324169369832,
    Int.negSucc 1670957559389, Int.ofNat 1354157024595, Int.negSucc 2928551220, Int.negSucc 579572193047, Int.ofNat 368401991492, Int.negSucc 18127148482, Int.negSucc 108326359104, Int.ofNat 72467511380,
    Int.negSucc 22223237457, Int.ofNat 359137099, Int.ofNat 4660907108, Int.negSucc 2922880577, Int.ofNat 825408512, Int.negSucc 155710058, Int.negSucc 44743008, Int.ofNat 48144407,
    Int.negSucc 19235508, Int.ofNat 7277316, Int.negSucc 2033465, Int.ofNat 427232, Int.negSucc 118667, Int.ofNat 12307, Int.negSucc 4269, Int.ofNat 154,
    Int.negSucc 95, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 39739286658148733552, Int.ofNat 79045202518687303048, Int.negSucc 74951469401909525778, Int.ofNat 60152601484930739715, Int.negSucc 29090214140372392535, Int.negSucc 13685677036997344519, Int.ofNat 51802626197817942868, Int.negSucc 68236304651275328742,
    Int.ofNat 59483420150548850938, Int.negSucc 37310611240161090490, Int.ofNat 16981002746579000283, Int.negSucc 5715080183167023174, Int.ofNat 1771369176282424625, Int.negSucc 746798575187313641, Int.ofNat 250591533125236324, Int.ofNat 54510389428399952,
    Int.negSucc 90104492656290491, Int.ofNat 10447489636780751, Int.ofNat 25223256088496053, Int.negSucc 9899393755902570, Int.negSucc 6128197297729895, Int.ofNat 5397989047971895, Int.ofNat 852555076358654, Int.negSucc 2592165090662411,
    Int.ofNat 381403454477409, Int.ofNat 1176322405386999, Int.negSucc 506239448526804, Int.negSucc 506069960722395, Int.ofNat 408176079585126, Int.ofNat 202482678222707, Int.negSucc 312359644083210, Int.negSucc 81176788598421,
    Int.ofNat 232664717929356, Int.ofNat 44479087791300, Int.negSucc 158730196753360, Int.negSucc 34854938924586, Int.ofNat 97146344925767, Int.ofNat 26674486946008, Int.negSucc 54800137901122, Int.negSucc 16504109375187,
    Int.ofNat 29804736059621, Int.ofNat 7859295627482, Int.negSucc 16186938094139, Int.negSucc 2461516663708, Int.ofNat 8841491281267, Int.negSucc 311438886900, Int.negSucc 4611919179287, Int.ofNat 1468553284421,
    Int.ofNat 1847557432107, Int.negSucc 1440331727660, Int.negSucc 165039146431, Int.ofNat 654474000193, Int.negSucc 304661579376, Int.negSucc 19647539341, Int.ofNat 102098432111, Int.negSucc 68211186130,
    Int.ofNat 20683076417, Int.ofNat 2472898430, Int.negSucc 4778410243, Int.ofNat 2388925090, Int.negSucc 857866234, Int.ofNat 69631661, Int.ofNat 57911445, Int.negSucc 39619389,
    Int.ofNat 19868735, Int.negSucc 6013085, Int.ofNat 1617286, Int.negSucc 436568, Int.ofNat 61175, Int.negSucc 18942, Int.ofNat 1077, Int.negSucc 508,
    Int.ofNat 3, Int.negSucc 8, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LHA_2_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 10966008231485398447, Int.negSucc 18250908434520594403, Int.ofNat 6814704852286640449, Int.ofNat 12505181467511083183, Int.negSucc 36811468231542092722, Int.ofNat 58301803453941210027, Int.negSucc 67290678334669361003, Int.ofNat 59483420150548850938,
    Int.negSucc 40230696599944402532, Int.ofNat 20320679367984913574, Int.negSucc 7461103652013688965, Int.ofNat 2206000338717939391, Int.negSucc 899737654333010214, Int.ofNat 469680965189082118, Int.negSucc 69543010434383605, Int.negSucc 116704026565652715,
    Int.ofNat 67854722747593222, Int.ofNat 14646282186768343, Int.negSucc 26437197941487968, Int.ofNat 2995029057940279, Int.ofNat 8377274671370944, Int.negSucc 3786650598520674, Int.negSucc 2125551806899050, Int.ofNat 2367636658654265,
    Int.ofNat 223875095511575, Int.negSucc 1264236289798115, Int.ofNat 250147313244374, Int.ofNat 614207087422302, Int.negSucc 308362153326367, Int.negSucc 280064385842910, Int.ofNat 265146691812518, Int.ofNat 140426538908901,
    Int.negSucc 202242141039486, Int.negSucc 91837033118235, Int.ofNat 141840736066131, Int.ofNat 69262531565748, Int.negSucc 92864801866180, Int.negSucc 49411772804950, Int.ofNat 57267246690297, Int.ofNat 30833865501933,
    Int.negSucc 33337492546534, Int.negSucc 16497772281281, Int.ofNat 18467327466280, Int.ofNat 7308121137664, Int.negSucc 9909259631523, Int.negSucc 2164949628618, Int.ofNat 5080521215992, Int.negSucc 362119661752,
    Int.negSucc 2095169956985, Int.ofNat 1066643227660, Int.ofNat 290344250678, Int.negSucc 598736056393, Int.ofNat 277654861170, Int.ofNat 35595871902, Int.negSucc 114621646651, Int.ofNat 62105557019,
    Int.negSucc 13387726887, Int.negSucc 2767712139, Int.ofNat 4650772394, Int.negSucc 2457731288, Int.ofNat 554824279, Int.negSucc 50620817, Int.negSucc 57077804, Int.ofNat 43917439,
    Int.negSucc 15559818, Int.ofNat 5311775, Int.negSucc 1442016, Int.ofNat 264653, Int.negSucc 75676, Int.ofNat 6210, Int.negSucc 2425, Int.ofNat 49,
    Int.negSucc 47, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 19819867812865981298, Int.negSucc 41893290366785948519, Int.ofNat 48072890206217184568, Int.negSucc 56183860071945882077, Int.ofNat 62503029832487861152, Int.negSucc 62452413202000973767, Int.ofNat 53378115126628130749, Int.negSucc 37310611240161090490,
    Int.ofNat 20320679367984913574, Int.negSucc 8182084175333789542, Int.ofNat 2489259523165420937, Int.negSucc 943177639399256809, Int.ofNat 613822927263186443, Int.negSucc 235909563557389574, Int.negSucc 84485605020326437, Int.ofNat 127789180458787594,
    Int.negSucc 24429338280079962, Int.negSucc 33925178922786867, Int.ofNat 20044921364572469, Int.ofNat 4759331554774866, Int.negSucc 8840869160314276, Int.ofNat 1396912294345231, Int.ofNat 3090477715331360, Int.negSucc 1774973124606542,
    Int.negSucc 829220861673384, Int.ofNat 1184729515061494, Int.ofNat 71743129079477, Int.negSucc 671554247113726, Int.ofNat 152669944366494, Int.ofNat 360692014812745, Int.negSucc 200228730816060, Int.negSucc 201793261592487,
    Int.ofNat 174598824922572, Int.ofNat 127893118604783, Int.negSucc 120824416827717, Int.negSucc 88501919023401, Int.ofNat 70774277287834, Int.ofNat 59135470417679, Int.negSucc 37906319310200, Int.negSucc 35089696910947,
    Int.ofNat 20338408502978, Int.ofNat 17967553190958, Int.negSucc 11652482204816, Int.negSucc 7740881705160, Int.ofNat 7119114778306, Int.ofNat 2353411041547, Int.negSucc 4298383532875, Int.ofNat 247159042212,
    Int.ofNat 2085684580342, Int.negSucc 1050860020287, Int.negSucc 431499831879, Int.ofNat 652483507721, Int.negSucc 207072051946, Int.negSucc 78859087692, Int.ofNat 106025792869, Int.negSucc 53486252346,
    Int.ofNat 11415466537, Int.ofNat 5004617628, Int.negSucc 4735654263, Int.ofNat 1833542294, Int.negSucc 536918171, Int.negSucc 10617791, Int.ofNat 70109929, Int.negSucc 34347264,
    Int.ofNat 15043027, Int.negSucc 4275510, Int.ofNat 1005514, Int.negSucc 273423, Int.ofNat 30770, Int.negSucc 10449, Int.ofNat 373, Int.negSucc 240,
    Int.negSucc 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 28772001584034271774, Int.ofNat 57647482789846403332, Int.negSucc 57492858820933060560, Int.ofNat 55795600346323112937, Int.negSucc 50915712774166049025, Int.ofNat 41876956983393695302, Int.negSucc 29577975391909536086, Int.ofNat 16981002746579000283,
    Int.negSucc 7461103652013688965, Int.ofNat 2489259523165420937, Int.negSucc 946087769672609506, Int.ofNat 671552214797929350, Int.negSucc 369286597451609787, Int.negSucc 13763403314888337, Int.ofNat 164263325004587431, Int.negSucc 80670266521504830,
    Int.negSucc 23109604404542412, Int.ofNat 38191478469231395, Int.negSucc 7094942702707101, Int.negSucc 10687713822269232, Int.ofNat 6864186004177608, Int.ofNat 1326783776756027, Int.negSucc 3423141296470229, Int.ofNat 833841563304582,
    Int.ofNat 1333763585387089, Int.negSucc 939889253127085, Int.negSucc 392412450585509, Int.ofNat 641182692517974, Int.ofNat 23431288007140, Int.negSucc 389584664347841, Int.ofNat 96401108890949, Int.ofNat 249247442187859,
    Int.negSucc 109517846609003, Int.negSucc 172407008141041, Int.ofNat 84559696693965, Int.ofNat 118530767195461, Int.negSucc 55955454505910, Int.negSucc 75847593599066, Int.ofNat 34950759691412, Int.ofNat 44274956535743,
    Int.negSucc 21399611273605, Int.negSucc 23520162924456, Int.ofNat 12958377131398, Int.ofNat 11237060041109, Int.negSucc 7844517933333, Int.negSucc 4448449290854, Int.ofNat 4668428433513, Int.ofNat 860361466310,
    Int.negSucc 2338548531203, Int.ofNat 604303233579, Int.ofNat 596946085720, Int.negSucc 559131154052, Int.ofNat 151076335041, Int.ofNat 88763430456, Int.negSucc 110392840760, Int.ofNat 46623867256,
    Int.negSucc 3987408498, Int.negSucc 5317889107, Int.ofNat 4158708980, Int.negSucc 1817246121, Int.ofNat 278200266, Int.ofNat 38940706, Int.negSucc 60522405, Int.ofNat 36050739,
    Int.negSucc 11330978, Int.ofNat 3368120, Int.negSucc 896277, Int.ofNat 133717, Int.negSucc 40871, Int.ofNat 2245, Int.negSucc 1113, Int.ofNat 1,
    Int.negSucc 17, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 21099409118591983008, Int.negSucc 41381846895431118633, Int.ofNat 38813477988600732596, Int.negSucc 34260039916055843629, Int.ofNat 27706421425164317063, Int.negSucc 19776938437487947889, Int.ofNat 11884858065270305719, Int.negSucc 5715080183167023174,
    Int.ofNat 2206000338717939391, Int.negSucc 943177639399256809, Int.ofNat 671552214797929350, Int.negSucc 418812937380166156, Int.ofNat 42726578835838369, Int.ofNat 174513453716608286, Int.negSucc 132276221596481075, Int.ofNat 2873894186034364,
    Int.ofNat 49859252339130178, Int.negSucc 24504789686413155, Int.negSucc 7110185464038990, Int.ofNat 12106241400503661, Int.negSucc 2833620360801646, Int.negSucc 3501814991677548, Int.ofNat 2866413072853431, Int.ofNat 293246389244466,
    Int.negSucc 1568275368519912, Int.ofNat 494259100672455, Int.ofNat 679847723558347, Int.negSucc 517538047634967, Int.negSucc 215461254514154, Int.ofNat 385854022014058, Int.ofNat 12715304695839, Int.negSucc 268218731108600,
    Int.ofNat 42831809194790, Int.ofNat 186704495363259, Int.negSucc 35254482905216, Int.negSucc 128649105080508, Int.ofNat 16780288178243, Int.ofNat 83704717498037, Int.negSucc 6295121906302, Int.negSucc 49538509978900,
    Int.ofNat 3389628637928, Int.ofNat 26347550362910, Int.negSucc 3376952927300, Int.negSucc 12578764278353, Int.ofNat 3554226293769, Int.ofNat 5134065789735, Int.negSucc 3144294237839, Int.negSucc 1243687120493,
    Int.ofNat 2032339115190, Int.negSucc 451779486220, Int.negSucc 664186709405, Int.ofNat 565058066412, Int.negSucc 82476939540, Int.negSucc 128192894447, Int.ofNat 98222170054, Int.negSucc 34139810116,
    Int.ofNat 2140152900, Int.ofNat 6433761045, Int.negSucc 4132095128, Int.ofNat 1175828953, Int.negSucc 227553700, Int.negSucc 66146098, Int.ofNat 69643806, Int.negSucc 26539101,
    Int.ofNat 9936368, Int.negSucc 2670171, Int.ofNat 515453, Int.negSucc 145750, Int.ofNat 11436, Int.negSucc 4687, Int.ofNat 53, Int.negSucc 86,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10561174414737589661, Int.ofNat 20408740055430835703, Int.negSucc 18322920434369048036, Int.ofNat 15069726280389589318, Int.negSucc 11087183708104335743, Int.ofNat 7069517591626870344, Int.negSucc 3797901925654507441, Int.ofNat 1771369176282424625,
    Int.negSucc 899737654333010214, Int.ofNat 613822927263186443, Int.negSucc 369286597451609787, Int.ofNat 42726578835838369, Int.ofNat 174595927720433451, Int.negSucc 161842695988389406, Int.ofNat 29403671087707921, Int.ofNat 52895747697943422,
    Int.negSucc 41932449566850082, Int.ofNat 1328901067180756, Int.ofNat 15278465183742064, Int.negSucc 8211807709868665, Int.negSucc 1720245011522057, Int.ofNat 4312515575337258, Int.negSucc 1525610606009222, Int.negSucc 1287096386917451,
    Int.ofNat 1425894411458251, Int.ofNat 49284907387349, Int.negSucc 820480474869419, Int.ofNat 276427182932881, Int.ofNat 378335315369258, Int.negSucc 303034934992326, Int.negSucc 143425567254026, Int.ofNat 259933943784261,
    Int.ofNat 46862012490698, Int.negSucc 198435772174377, Int.negSucc 17466468155488, Int.ofNat 134884552393120, Int.ofNat 8930435726422, Int.negSucc 82707850651228, Int.negSucc 3619648262437, Int.ofNat 47006552843090,
    Int.negSucc 530944679607, Int.negSucc 25335587246835, Int.ofNat 2763389963447, Int.ofNat 13010152399987, Int.negSucc 3416310416311, Int.negSucc 6085865420803, Int.ofNat 3143313607154, Int.ofNat 2071913953189,
    Int.negSucc 2157069698349, Int.negSucc 1039298472, Int.ofNat 820650347299, Int.negSucc 433664340943, Int.ofNat 4427093320, Int.ofNat 126267019240, Int.negSucc 91233879137, Int.ofNat 27407463825,
    Int.ofNat 3982400122, Int.negSucc 6528322938, Int.ofNat 3161514963, Int.negSucc 1089280770, Int.ofNat 50504839, Int.ofNat 92533699, Int.negSucc 53495357, Int.ofNat 25625631,
    Int.negSucc 7228506, Int.ofNat 1773811, Int.negSucc 475540, Int.ofNat 50968, Int.negSucc 18052, Int.ofNat 430, Int.negSucc 389, Int.negSucc 7,
    Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4073732630084090801, Int.negSucc 7788706154157543190, Int.ofNat 6779395338353254284, Int.negSucc 5317093010996994455, Int.ofNat 3705795358876160142, Int.negSucc 2282662159608359967, Int.ofNat 1288561234581414280, Int.negSucc 746798575187313641,
    Int.ofNat 469680965189082118, Int.negSucc 235909563557389574, Int.negSucc 13763403314888337, Int.ofNat 174513453716608286, Int.negSucc 161842695988389406, Int.ofNat 40489832209477028, Int.ofNat 51785301563232778, Int.negSucc 54195002337612038,
    Int.ofNat 11184117366058179, Int.ofNat 15879385431651889, Int.negSucc 13470657982071938, Int.ofNat 1370213908757900, Int.ofNat 4680973610321907, Int.negSucc 3390595331384500, Int.negSucc 187920724740046, Int.ofNat 1833162050531843,
    Int.negSucc 900084721367512, Int.negSucc 584000844764826, Int.ofNat 784682619963977, Int.ofNat 15268970248889, Int.negSucc 463802162196386, Int.ofNat 169952967135458, Int.ofNat 237902856206474, Int.negSucc 194559022820320,
    Int.negSucc 129056834289698, Int.ofNat 163312320582827, Int.ofNat 82387984589194, Int.negSucc 119598738035281, Int.negSucc 55750512836539, Int.ofNat 79634419988136, Int.ofNat 34667321302429, Int.negSucc 48588139645722,
    Int.negSucc 18313013389049, Int.ofNat 27311745868194, Int.ofNat 7578972686077, Int.negSucc 14303331826193, Int.negSucc 1653778566446, Int.ofNat 6883298862659, Int.negSucc 1016177879406, Int.negSucc 2596976475090,
    Int.ofNat 1514100802274, Int.ofNat 277458075978, Int.negSucc 768016719598, Int.ofNat 373005536064, Int.ofNat 46737989732, Int.negSucc 149851982550, Int.ofNat 76253379962, Int.negSucc 13365349187,
    Int.negSucc 5131801405, Int.ofNat 6260943117, Int.negSucc 3006776059, Int.ofNat 543081131, Int.ofNat 8809193, Int.negSucc 86605153, Int.ofNat 56693857, Int.negSucc 17726367,
    Int.ofNat 5464152, Int.negSucc 1423470, Int.ofNat 202209, Int.negSucc 63812, Int.ofNat 2518, Int.negSucc 1615, Int.negSucc 21, Int.negSucc 21,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1378665361804602424, Int.ofNat 2623831071836780555, Int.negSucc 2257435003825481258, Int.ofNat 1750793035988848038, Int.negSucc 1225283441091273655, Int.ofNat 784708868460531102, Int.negSucc 470197492742240402, Int.ofNat 250591533125236324,
    Int.negSucc 69543010434383605, Int.negSucc 84485605020326437, Int.ofNat 164263325004587431, Int.negSucc 132276221596481075, Int.ofNat 29403671087707921, Int.ofNat 51785301563232778, Int.negSucc 58517960991731926, Int.ofNat 17708054727058770,
    Int.ofNat 15002990495676858, Int.negSucc 17524750669624627, Int.ofNat 4799619083874183, Int.ofNat 4207729695453439, Int.negSucc 4814771017614617, Int.ofNat 1298438129822715, Int.ofNat 1561155119668617, Int.negSucc 1689623863272105,
    Int.ofNat 116597843172554, Int.ofNat 925363924879723, Int.negSucc 520845567362561, Int.negSucc 324695119588775, Int.ofNat 450152885352308, Int.ofNat 11522487050335, Int.negSucc 301380762901530, Int.ofNat 106047621963285,
    Int.ofNat 192247245748226, Int.negSucc 115139328373600, Int.negSucc 125638343509471, Int.ofNat 83575967634990, Int.ofNat 80875742790434, Int.negSucc 50939422440239, Int.negSucc 47485260768757, Int.ofNat 29346441279264,
    Int.ofNat 24136518112415, Int.negSucc 17125933125453, Int.negSucc 10117467418148, Int.ofNat 10218855509689, Int.ofNat 2843375923577, Int.negSucc 5901669666770, Int.ofNat 464105359529, Int.ofNat 2771778269399,
    Int.negSucc 1378577007434, Int.negSucc 606499049174, Int.ofNat 845492686921, Int.negSucc 225981767976, Int.negSucc 126287286332, Int.ofNat 133506643258, Int.negSucc 58375985920, Int.ofNat 8170966411,
    Int.ofNat 8538503693, Int.negSucc 6043668034, Int.ofNat 1879925207, Int.negSucc 424829782, Int.negSucc 85927188, Int.ofNat 102738627, Int.negSucc 39053031, Int.ofNat 15054422,
    Int.negSucc 3916980, Int.ofNat 721422, Int.negSucc 207729, Int.ofNat 12222, Int.negSucc 6162, Int.negSucc 47, Int.negSucc 93, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 417457688033607189, Int.negSucc 790166077185412911, Int.ofNat 668129087417726669, Int.negSucc 500385718237358978, Int.ofNat 324500772527050865, Int.negSucc 168421504231066857, Int.ofNat 42287452132393132, Int.ofNat 54510389428399952,
    Int.negSucc 116704026565652715, Int.ofNat 127789180458787594, Int.negSucc 80670266521504830, Int.ofNat 2873894186034364, Int.ofNat 52895747697943422, Int.negSucc 54195002337612038, Int.ofNat 17708054727058770, Int.ofNat 14424552383969493,
    Int.negSucc 19644587356039793, Int.ofNat 7476608974873215, Int.ofNat 3432382301877669, Int.negSucc 5714073534444374, Int.ofNat 2644469514380400, Int.ofNat 860022093470989, Int.negSucc 2089414720345842, Int.ofNat 953866317012501,
    Int.ofNat 625324821721054, Int.negSucc 940969154664491, Int.ofNat 111573903711708, Int.ofNat 518749649434377, Int.negSucc 295693358876830, Int.negSucc 192856380297429, Int.ofNat 282014585832517, Int.ofNat 28369755279569,
    Int.negSucc 225826125062086, Int.ofNat 28451767564409, Int.ofNat 164211930004496, Int.negSucc 36993103515319, Int.negSucc 108062053421351, Int.ofNat 31065391614387, Int.ofNat 64246323725405, Int.negSucc 22877757483249,
    Int.negSucc 34578344430700, Int.ofNat 15615263004099, Int.ofNat 16693902231125, Int.negSucc 10083522366096, Int.negSucc 6783036577138, Int.ofNat 6143081353844, Int.ofNat 1623567144644, Int.negSucc 3145860584399,
    Int.ofNat 528769917690, Int.ofNat 912906560080, Int.negSucc 661471880863, Int.ofNat 106242406150, Int.ofNat 143523331219, Int.negSucc 131913148479, Int.ofNat 43758945224, Int.ofNat 3667429986,
    Int.negSucc 8685460017, Int.ofNat 4625502787, Int.negSucc 1650504756, Int.ofNat 76607681, Int.ofNat 131908489, Int.negSucc 75847150, Int.ofNat 36894198, Int.negSucc 9918356,
    Int.ofNat 2328808, Int.negSucc 624555, Int.ofNat 51772, Int.negSucc 21693, Int.negSucc 8, Int.negSucc 384, Int.negSucc 13, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 68025271917250826, Int.ofNat 122036742094464914, Int.negSucc 84082311715076763, Int.ofNat 32651461535469019, Int.ofNat 19582361432321798, Int.negSucc 61931092723442097, Int.ofNat 87132241406426623, Int.negSucc 90104492656290491,
    Int.ofNat 67854722747593222, Int.negSucc 24429338280079962, Int.negSucc 23109604404542412, Int.ofNat 49859252339130178, Int.negSucc 41932449566850082, Int.ofNat 11184117366058179, Int.ofNat 15002990495676858, Int.negSucc 19644587356039793,
    Int.ofNat 8489293549649097, Int.ofNat 2837281381479016, Int.negSucc 6192616340557141, Int.ofNat 3585693284271385, Int.ofNat 115800703321905, Int.negSucc 2082907752124600, Int.ofNat 1625139817537829, Int.ofNat 80858446771522,
    Int.negSucc 1067674326625565, Int.ofNat 617113374074116, Int.ofNat 321299896540632, Int.negSucc 550954709915741, Int.ofNat 68935369424554, Int.ofNat 310336941210343, Int.negSucc 190767695113030, Int.negSucc 139681754276039,
    Int.ofNat 192285689006745, Int.ofNat 62150696656664, Int.negSucc 154511080750528, Int.negSucc 33112882404659, Int.ofNat 109233449094479, Int.ofNat 18915325051688, Int.negSucc 68778609096772, Int.negSucc 8663046473083,
    Int.ofNat 38571400795171, Int.ofNat 1632205897165, Int.negSucc 19295605050361, Int.ofNat 2029225692853, Int.ofNat 8375172646284, Int.negSucc 3099468426175, Int.negSucc 2564897446419, Int.ofNat 2422374899095,
    Int.negSucc 110212274784, Int.negSucc 970858783425, Int.ofNat 603493440742, Int.ofNat 10781529694, Int.negSucc 194986004014, Int.ofNat 105271439675, Int.negSucc 20714714124, Int.negSucc 6132053199,
    Int.ofNat 8795130336, Int.negSucc 4192364018, Int.ofNat 703486818, Int.ofNat 28326127, Int.negSucc 124040896, Int.ofNat 79374457, Int.negSucc 23102516, Int.ofNat 6824567,
    Int.negSucc 1738745, Int.ofNat 195953, Int.negSucc 70715, Int.ofNat 629, Int.negSucc 1461, Int.negSucc 48, Int.negSucc 11, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19498169317683569, Int.ofNat 41325636725385319, Int.negSucc 46953157054240487, Int.ofNat 52492538548766681, Int.negSucc 53829444508593601, Int.ofNat 47738111686068583, Int.negSucc 32841614355202587, Int.ofNat 10447489636780751,
    Int.ofNat 14646282186768343, Int.negSucc 33925178922786867, Int.ofNat 38191478469231395, Int.negSucc 24504789686413155, Int.ofNat 1328901067180756, Int.ofNat 15879385431651889, Int.negSucc 17524750669624627, Int.ofNat 7476608974873215,
    Int.ofNat 2837281381479016, Int.negSucc 6341659157085597, Int.ofNat 4097637326581997, Int.negSucc 401722339598861, Int.negSucc 1890411314736388, Int.ofNat 2009994751921217, Int.negSucc 515766575694116, Int.negSucc 919395696318556,
    Int.ofNat 982828106589450, Int.negSucc 52025651838124, Int.negSucc 607237224897434, Int.ofNat 369200300032257, Int.ofNat 196473298909503, Int.negSucc 336140829697476, Int.ofNat 42004614906446, Int.ofNat 226074727728486,
    Int.negSucc 124909899595734, Int.negSucc 139692120802753, Int.ofNat 119382010446226, Int.ofNat 83575824413827, Int.negSucc 84938405662974, Int.negSucc 45912795711558, Int.ofNat 52634377820237, Int.ofNat 21163272216009,
    Int.negSucc 30460243482600, Int.negSucc 6966983179523, Int.ofNat 16845147867577, Int.ofNat 212580962887, Int.negSucc 8648016256785, Int.ofNat 2253278654216, Int.ofNat 3544208301260, Int.negSucc 2310223079161,
    Int.negSucc 602307976482, Int.ofNat 1145953324334, Int.negSucc 347346980665, Int.negSucc 144260949067, Int.ofNat 172597149674, Int.negSucc 79302947757, Int.ofNat 10750502890, Int.ofNat 12252112011,
    Int.negSucc 8131263108, Int.ofNat 2354164256, Int.negSucc 486176440, Int.negSucc 147806613, Int.ofNat 145521377, Int.negSucc 49371509, Int.ofNat 18171646, Int.negSucc 4492636,
    Int.ofNat 671655, Int.negSucc 213963, Int.ofNat 4421, Int.negSucc 5155, Int.negSucc 167, Int.negSucc 48, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6969079062092579, Int.negSucc 13229171026381994, Int.ofNat 10836353783664809, Int.negSucc 6314167372531959, Int.negSucc 623952734145118, Int.ofNat 9427529798087350, Int.negSucc 18524521066555565, Int.ofNat 25223256088496053,
    Int.negSucc 26437197941487968, Int.ofNat 20044921364572469, Int.negSucc 7094942702707101, Int.negSucc 7110185464038990, Int.ofNat 15278465183742064, Int.negSucc 13470657982071938, Int.ofNat 4799619083874183, Int.ofNat 3432382301877669,
    Int.negSucc 6192616340557141, Int.ofNat 4097637326581997, Int.negSucc 582676012930779, Int.negSucc 1772034447434538, Int.ofNat 2165760231113972, Int.negSucc 970100106233237, Int.negSucc 638480074283814, Int.ofNat 1188515385850680,
    Int.negSucc 453287211785259, Int.negSucc 464131051336965, Int.ofNat 596716865071266, Int.negSucc 44914750481743, Int.negSucc 359307459339926, Int.ofNat 219786333346482, Int.ofNat 127821120761681, Int.negSucc 231215520293364,
    Int.negSucc 2027949275475, Int.ofNat 187998044254038, Int.negSucc 42877108142238, Int.negSucc 132354227371985, Int.ofNat 48086045146380, Int.ofNat 82124441787218, Int.negSucc 38770894497597, Int.negSucc 44883778835859,
    Int.ofNat 26616042252070, Int.ofNat 21246636456995, Int.negSucc 16389590992718, Int.negSucc 8049467100499, Int.ofNat 9163624027025, Int.ofNat 1506483073530, Int.negSucc 4251408956581, Int.ofNat 922571139060,
    Int.ofNat 1113850201453, Int.negSucc 882402927733, Int.ofNat 164820587786, Int.ofNat 184096239808, Int.negSucc 173749734355, Int.ofNat 53358364291, Int.ofNat 8108175062, Int.negSucc 11968235417,
    Int.ofNat 5790396196, Int.negSucc 1912250451, Int.negSucc 29849471, Int.ofNat 210340752, Int.negSucc 96150950, Int.ofNat 43883548, Int.negSucc 10797019, Int.ofNat 2102347,
    Int.negSucc 602222, Int.ofNat 21445, Int.negSucc 16931, Int.negSucc 534, Int.negSucc 184, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7118747243770328, Int.negSucc 14506841403980996, Int.ofNat 15281875830409821, Int.negSucc 16269300558092884, Int.ofNat 17008192759193294, Int.negSucc 16703934310609027, Int.ofNat 14545564516023523, Int.negSucc 9899393755902570,
    Int.ofNat 2995029057940279, Int.ofNat 4759331554774866, Int.negSucc 10687713822269232, Int.ofNat 12106241400503661, Int.negSucc 8211807709868665, Int.ofNat 1370213908757900, Int.ofNat 4207729695453439, Int.negSucc 5714073534444374,
    Int.ofNat 3585693284271385, Int.negSucc 401722339598861, Int.negSucc 1772034447434538, Int.ofNat 2202059365285640, Int.negSucc 1168670407655217, Int.negSucc 393639795562599, Int.ofNat 1250373372374544, Int.negSucc 774462151754470,
    Int.negSucc 256656721301284, Int.ofNat 703977283498574, Int.negSucc 317010555074588, Int.negSucc 268149249575204, Int.ofNat 366638281370506, Int.negSucc 33785159289581, Int.negSucc 228596497277461, Int.ofNat 150678493513363,
    Int.ofNat 110897730462179, Int.negSucc 161973480184624, Int.negSucc 50216251002844, Int.ofNat 130356874676545, Int.ofNat 22300928916627, Int.negSucc 88167523105926, Int.negSucc 7527410895957, Int.ofNat 51341858408164,
    Int.negSucc 701556600816, Int.negSucc 25847505091869, Int.ofNat 4289674914365, Int.ofNat 10909275622315, Int.negSucc 4738763912863, Int.negSucc 3112734539225, Int.ofNat 3315721022554, Int.negSucc 255442976084,
    Int.negSucc 1279173251530, Int.ofNat 797330200946, Int.ofNat 36592719649, Int.negSucc 263756356882, Int.ofNat 127341731226, Int.negSucc 17539884181, Int.negSucc 11025030345, Int.ofNat 11493566201,
    Int.negSucc 4898982226, Int.ofNat 516191940, Int.ofNat 172558760, Int.negSucc 168034183, Int.ofNat 95584216, Int.negSucc 24185103, Int.ofNat 6041619, Int.negSucc 1579837,
    Int.ofNat 86401, Int.negSucc 51882, Int.negSucc 1572, Int.negSucc 656, Int.negSucc 28, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3424066071069290, Int.ofNat 6614074488132127, Int.negSucc 5907008180398126, Int.ofNat 4619173176430036, Int.negSucc 2688463058596798, Int.ofNat 69542474042219, Int.ofNat 3023190690014880, Int.negSucc 6128197297729895,
    Int.ofNat 8377274671370944, Int.negSucc 8840869160314276, Int.ofNat 6864186004177608, Int.negSucc 2833620360801646, Int.negSucc 1720245011522057, Int.ofNat 4680973610321907, Int.negSucc 4814771017614617, Int.ofNat 2644469514380400,
    Int.ofNat 115800703321905, Int.negSucc 1890411314736388, Int.ofNat 2165760231113972, Int.negSucc 1168670407655217, Int.negSucc 300153971691855, Int.ofNat 1218558551888927, Int.negSucc 967372109176794, Int.negSucc 56422517620655,
    Int.ofNat 717144007790067, Int.negSucc 509999965004677, Int.negSucc 113683293713418, Int.ofNat 436171467757397, Int.negSucc 200274683788967, Int.negSucc 170195073353910, Int.ofNat 244648100870213, Int.negSucc 23138412969068,
    Int.negSucc 187665058658655, Int.ofNat 95235448865084, Int.ofNat 120483972515474, Int.negSucc 92987758272843, Int.negSucc 67246275905479, Int.ofNat 66807186207783, Int.ofNat 30983796259447, Int.negSucc 41558362640790,
    Int.negSucc 10048905410445, Int.ofNat 23559646183543, Int.ofNat 238476473222, Int.negSucc 12038777279972, Int.ofNat 3108665093632, Int.ofNat 4907265601818, Int.negSucc 3071223310935, Int.negSucc 934939312165,
    Int.ofNat 1530572917361, Int.negSucc 372207959316, Int.negSucc 238392304188, Int.ofNat 217904695101, Int.negSucc 83786023176, Int.ofNat 3755185614, Int.ofNat 18323648345, Int.negSucc 9851964248,
    Int.ofNat 2065929929, Int.negSucc 221736789, Int.negSucc 253992511, Int.ofNat 185552340, Int.negSucc 50598741, Int.ofNat 15993232, Int.negSucc 3869598, Int.ofNat 306329,
    Int.negSucc 148611, Int.negSucc 4269, Int.negSucc 2185, Int.negSucc 96, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2094320595044659, Int.ofNat 4315637830828111, Int.negSucc 4667137286611089, Int.ofNat 5187666920582629, Int.negSucc 5739960752745791, Int.ofNat 6142680683837692, Int.negSucc 6113568056550191, Int.ofNat 5397989047971895,
    Int.negSucc 3786650598520674, Int.ofNat 1396912294345231, Int.ofNat 1326783776756027, Int.negSucc 3501814991677548, Int.ofNat 4312515575337258, Int.negSucc 3390595331384500, Int.ofNat 1298438129822715, Int.ofNat 860022093470989,
    Int.negSucc 2082907752124600, Int.ofNat 2009994751921217, Int.negSucc 970100106233237, Int.negSucc 393639795562599, Int.ofNat 1218558551888927, Int.negSucc 1029085640786350, Int.ofNat 91299672820377, Int.ofNat 690334471694974,
    Int.negSucc 634637927454635, Int.ofNat 39315442295785, Int.ofNat 410813623973160, Int.negSucc 332291020001537, Int.negSucc 66480676566141, Int.ofNat 273058140475370, Int.negSucc 130558723687567, Int.negSucc 128233222311713,
    Int.ofNat 184881394108525, Int.ofNat 24783508405757, Int.negSucc 160935784613390, Int.ofNat 23082447007428, Int.ofNat 111075898072531, Int.negSucc 35070186800559, Int.negSucc 64561910289943, Int.ofNat 30299447295398,
    Int.ofNat 31857447811350, Int.negSucc 20829270026665, Int.negSucc 12661955306356, Int.ofNat 12244247073669, Int.ofNat 2963982851586, Int.negSucc 5859351607922, Int.ofNat 775631929518, Int.ofNat 1702768184892,
    Int.negSucc 1044701854510, Int.ofNat 75303579905, Int.ofNat 272637781416, Int.negSucc 203126442759, Int.ofNat 44976535270, Int.ofNat 20992067336, Int.negSucc 16064715480, Int.ofNat 5581668595,
    Int.negSucc 1459615276, Int.negSucc 297815933, Int.ofNat 313003287, Int.negSucc 99087143, Int.ofNat 39064513, Int.negSucc 8864073, Int.ofNat 981328, Int.negSucc 398571,
    Int.negSucc 10660, Int.negSucc 6828, Int.negSucc 308, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1748917453690247, Int.negSucc 3434343538825053, Int.ofNat 3249297262024312, Int.negSucc 2890591086512873, Int.ofNat 2325359198492279, Int.negSucc 1499608201936260, Int.ofNat 416769964484593, Int.ofNat 852555076358654,
    Int.negSucc 2125551806899050, Int.ofNat 3090477715331360, Int.negSucc 3423141296470229, Int.ofNat 2866413072853431, Int.negSucc 1525610606009222, Int.negSucc 187920724740046, Int.ofNat 1561155119668617, Int.negSucc 2089414720345842,
    Int.ofNat 1625139817537829, Int.negSucc 515766575694116, Int.negSucc 638480074283814, Int.ofNat 1250373372374544, Int.negSucc 967372109176794, Int.ofNat 91299672820377, Int.ofNat 673892543646288, Int.negSucc 719235109176102,
    Int.ofNat 147502357065777, Int.ofNat 368179338194671, Int.negSucc 413826974799718, Int.ofNat 64942567337939, Int.ofNat 253737186568713, Int.negSucc 216596417821149, Int.negSucc 36255853080745, Int.ofNat 190546828118607,
    Int.negSucc 87247829125315, Int.negSucc 124830028503407, Int.ofNat 119433316945918, Int.ofNat 70219251338709, Int.negSucc 101168645626806, Int.negSucc 32879137457405, Int.ofNat 67109120365109, Int.ofNat 10359753259906,
    Int.negSucc 36891482004529, Int.ofNat 757025074473, Int.ofNat 16775235023389, Int.negSucc 4407505156326, Int.negSucc 5531688822582, Int.ofNat 3886035171520, Int.ofNat 381048768393, Int.negSucc 1748279939072,
    Int.ofNat 818557152680, Int.ofNat 192366170366, Int.negSucc 355332913708, Int.ofNat 124161829041, Int.ofNat 6723375131, Int.negSucc 20430970343, Int.ofNat 12330715501, Int.negSucc 4275471443,
    Int.negSucc 138876769, Int.ofNat 431333208, Int.negSucc 182038983, Int.ofNat 88048708, Int.negSucc 19020667, Int.ofNat 2882627, Int.negSucc 1002251, Int.negSucc 24333,
    Int.negSucc 20070, Int.negSucc 924, Int.negSucc 13, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 542971383726270, Int.negSucc 1152190367007919, Int.ofNat 1314139688822886, Int.negSucc 1587878878652278, Int.ofNat 1910445112425580, Int.negSucc 2255111945796126, Int.ofNat 2511030630531166, Int.negSucc 2592165090662411,
    Int.ofNat 2367636658654265, Int.negSucc 1774973124606542, Int.ofNat 833841563304582, Int.ofNat 293246389244466, Int.negSucc 1287096386917451, Int.ofNat 1833162050531843, Int.negSucc 1689623863272105, Int.ofNat 953866317012501,
    Int.ofNat 80858446771522, Int.negSucc 919395696318556, Int.ofNat 1188515385850680, Int.negSucc 774462151754470, Int.negSucc 56422517620655, Int.ofNat 690334471694974, Int.negSucc 719235109176102, Int.ofNat 186830814965789,
    Int.ofNat 362158649301907, Int.negSucc 454654369745850, Int.ofNat 154228664017464, Int.ofNat 211650148520888, Int.negSucc 287689879191140, Int.ofNat 53063420741298, Int.ofNat 168012990001587, Int.negSucc 164421076278827,
    Int.negSucc 31940194819109, Int.ofNat 162570939119913, Int.negSucc 34727427068491, Int.negSucc 115581643752569, Int.ofNat 48071327141572, Int.ofNat 64986863248687, Int.negSucc 39528868295710, Int.negSucc 28367559169525,
    Int.ofNat 26575947309362, Int.ofNat 7967504963924, Int.negSucc 15367185427251, Int.ofNat 831402315265, Int.ofNat 7110753015509, Int.negSucc 2968679896779, Int.negSucc 1919040514678, Int.ofNat 1907559343495,
    Int.negSucc 155239054350, Int.negSucc 451749102962, Int.ofNat 242627871233, Int.negSucc 46945298554, Int.negSucc 16197341392, Int.ofNat 23319642584, Int.negSucc 9482845558, Int.ofNat 593831686,
    Int.ofNat 389486551, Int.negSucc 314475034, Int.ofNat 182791925, Int.negSucc 38300652, Int.ofNat 7836950, Int.negSucc 2365628, Int.negSucc 50173, Int.negSucc 55587,
    Int.negSucc 2614, Int.negSucc 39, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 908606906113056, Int.ofNat 1814185652692877, Int.negSucc 1761120621885814, Int.ofNat 1681083827774448, Int.negSucc 1511230937584846, Int.ofNat 1263085181349434, Int.negSucc 875267090836169, Int.ofNat 381403454477409,
    Int.ofNat 223875095511575, Int.negSucc 829220861673384, Int.ofNat 1333763585387089, Int.negSucc 1568275368519912, Int.ofNat 1425894411458251, Int.negSucc 900084721367512, Int.ofNat 116597843172554, Int.ofNat 625324821721054,
    Int.negSucc 1067674326625565, Int.ofNat 982828106589450, Int.negSucc 453287211785259, Int.negSucc 256656721301284, Int.ofNat 717144007790067, Int.negSucc 634637927454635, Int.ofNat 147502357065777, Int.ofNat 362158649301907,
    Int.negSucc 467254278282877, Int.ofNat 176883751732984, Int.ofNat 175596252897781, Int.negSucc 311506562061982, Int.ofNat 123469517321193, Int.ofNat 144823099124807, Int.negSucc 202993967462841, Int.ofNat 42194465187122,
    Int.ofNat 147777681942529, Int.negSucc 126772644919643, Int.negSucc 68728724408996, Int.ofNat 124629861248180, Int.ofNat 14194567179551, Int.negSucc 87333312999499, Int.ofNat 10605127848822, Int.ofNat 49344644514180,
    Int.negSucc 15998820127794, Int.negSucc 22772049387529, Int.ofNat 12867369287218, Int.ofNat 7615578196778, Int.negSucc 7518095433423, Int.negSucc 729192632798, Int.ofNat 2819168388530, Int.negSucc 885143054231,
    Int.negSucc 311944811247, Int.ofNat 379120033395, Int.negSucc 169123163680, Int.ofNat 7436733151, Int.ofNat 37802099096, Int.negSucc 17517132528, Int.ofNat 2651203452, Int.negSucc 147041652,
    Int.negSucc 511931315, Int.ofNat 347930113, Int.negSucc 72521556, Int.ofNat 19845921, Int.negSucc 5245574, Int.negSucc 91206, Int.negSucc 145301, Int.negSucc 6970,
    Int.negSucc 107, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 86084420777625, Int.ofNat 194046201159252, Int.negSucc 283082210198265, Int.ofNat 411238595755472, Int.negSucc 597546766124498, Int.ofNat 797514518597523, Int.negSucc 1015696276956935, Int.ofNat 1176322405386999,
    Int.negSucc 1264236289798115, Int.ofNat 1184729515061494, Int.negSucc 939889253127085, Int.ofNat 494259100672455, Int.ofNat 49284907387349, Int.negSucc 584000844764826, Int.ofNat 925363924879723, Int.negSucc 940969154664491,
    Int.ofNat 617113374074116, Int.negSucc 52025651838124, Int.negSucc 464131051336965, Int.ofNat 703977283498574, Int.negSucc 509999965004677, Int.ofNat 39315442295785, Int.ofNat 368179338194671, Int.negSucc 454654369745850,
    Int.ofNat 176883751732984, Int.ofNat 162482140187582, Int.negSucc 296593164100966, Int.ofNat 165315272452809, Int.ofNat 103449830397537, Int.negSucc 217113256321351, Int.ofNat 85910082851439, Int.ofNat 107144071647911,
    Int.negSucc 158665527399183, Int.ofNat 5111734500621, Int.ofNat 142733165520560, Int.negSucc 58719958091850, Int.negSucc 93237455690214, Int.ofNat 62658578277403, Int.ofNat 46794052239245, Int.negSucc 44739219462828,
    Int.negSucc 16694069031663, Int.ofNat 24864786572713, Int.ofNat 1997173192353, Int.negSucc 10546531482302, Int.ofNat 2559059835740, Int.ofNat 2544527474929, Int.negSucc 2000405951947, Int.ofNat 308693028714,
    Int.ofNat 476892489462, Int.negSucc 381795642929, Int.ofNat 64219887116, Int.ofNat 50431295693, Int.negSucc 27714510167, Int.ofNat 7402255877, Int.negSucc 1762805169, Int.negSucc 786445302,
    Int.ofNat 601617308, Int.negSucc 129460399, Int.ofNat 47032949, Int.negSucc 10934151, Int.negSucc 137900, Int.negSucc 358963, Int.negSucc 17566, Int.negSucc 276,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 479068901370768, Int.negSucc 958648563382485, Int.ofNat 953784310566924, Int.negSucc 939454138277491, Int.ofNat 902993580177972, Int.negSucc 827662372812752, Int.ofNat 703099104119980, Int.negSucc 506239448526804,
    Int.ofNat 250147313244374, Int.ofNat 71743129079477, Int.negSucc 392412450585509, Int.ofNat 679847723558347, Int.negSucc 820480474869419, Int.ofNat 784682619963977, Int.negSucc 520845567362561, Int.ofNat 111573903711708,
    Int.ofNat 321299896540632, Int.negSucc 607237224897434, Int.ofNat 596716865071266, Int.negSucc 317010555074588, Int.negSucc 113683293713418, Int.ofNat 410813623973160, Int.negSucc 413826974799718, Int.ofNat 154228664017464,
    Int.ofNat 175596252897781, Int.negSucc 296593164100966, Int.ofNat 178320418537423, Int.ofNat 58903618029224, Int.negSucc 217984526227165, Int.ofNat 129702627102309, Int.ofNat 67220472511544, Int.negSucc 155043930176283,
    Int.ofNat 68064918546208, Int.ofNat 101559698201375, Int.negSucc 115663792491696, Int.negSucc 43920582473801, Int.ofNat 98485217435978, Int.ofNat 7282570736621, Int.negSucc 60051318032909, Int.ofNat 8647130878982,
    Int.ofNat 27503683644418, Int.negSucc 11374950470446, Int.negSucc 8210796221719, Int.ofNat 7942256477817, Int.negSucc 79993753178, Int.negSucc 3262229181513, Int.ofNat 1604040972109, Int.ofNat 432568882689,
    Int.negSucc 671574327729, Int.ofNat 168572787300, Int.ofNat 46990305630, Int.negSucc 37629147870, Int.ofNat 17115060723, Int.negSucc 5275762246, Int.negSucc 1139861908, Int.ofNat 927695837,
    Int.negSucc 218634483, Int.ofNat 104691360, Int.negSucc 21432656, Int.negSucc 141726, Int.negSucc 839246, Int.negSucc 41888, Int.negSucc 669, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44028522007985, Int.ofNat 80855404619328, Int.negSucc 33554683833342, Int.negSucc 28947734282112, Int.ofNat 129099709396300, Int.negSucc 241936756904034, Int.ofNat 377136394948838, Int.negSucc 506069960722395,
    Int.ofNat 614207087422302, Int.negSucc 671554247113726, Int.ofNat 641182692517974, Int.negSucc 517538047634967, Int.ofNat 276427182932881, Int.ofNat 15268970248889, Int.negSucc 324695119588775, Int.ofNat 518749649434377,
    Int.negSucc 550954709915741, Int.ofNat 369200300032257, Int.negSucc 44914750481743, Int.negSucc 268149249575204, Int.ofNat 436171467757397, Int.negSucc 332291020001537, Int.ofNat 64942567337939, Int.ofNat 211650148520888,
    Int.negSucc 311506562061982, Int.ofNat 165315272452809, Int.ofNat 58903618029224, Int.negSucc 216311711394571, Int.ofNat 169191767393973, Int.ofNat 38587777030594, Int.negSucc 160870266790007, Int.ofNat 107852316709243,
    Int.ofNat 49824920657663, Int.negSucc 139644219650455, Int.ofNat 31483539121895, Int.ofNat 100362163568707, Int.negSucc 56257400593797, Int.negSucc 48745473673707, Int.ofNat 47727698652439, Int.ofNat 13630781655390,
    Int.negSucc 29708421908791, Int.ofNat 2216579828333, Int.ofNat 13955444160326, Int.negSucc 5630232315277, Int.negSucc 4061772599319, Int.ofNat 3517525316206, Int.ofNat 87958171297, Int.negSucc 950157988217,
    Int.ofNat 333894604460, Int.negSucc 516449718, Int.negSucc 43005119172, Int.ofNat 35200778681, Int.negSucc 11537817355, Int.negSucc 1552989186, Int.ofNat 1224045019, Int.negSucc 350955974,
    Int.ofNat 219508086, Int.negSucc 39508688, Int.ofNat 38807, Int.negSucc 1859089, Int.negSucc 94637, Int.negSucc 1536, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 260260106628922, Int.ofNat 512915161548458, Int.negSucc 528558064602533, Int.ofNat 524435400789295, Int.negSucc 534682322520002, Int.ofNat 511735729170957, Int.negSucc 485500313062643, Int.ofNat 408176079585126,
    Int.negSucc 308362153326367, Int.ofNat 152669944366494, Int.ofNat 23431288007140, Int.negSucc 215461254514154, Int.ofNat 378335315369258, Int.negSucc 463802162196386, Int.ofNat 450152885352308, Int.negSucc 295693358876830,
    Int.ofNat 68935369424554, Int.ofNat 196473298909503, Int.negSucc 359307459339926, Int.ofNat 366638281370506, Int.negSucc 200274683788967, Int.negSucc 66480676566141, Int.ofNat 253737186568713, Int.negSucc 287689879191140,
    Int.ofNat 123469517321193, Int.ofNat 103449830397537, Int.negSucc 217984526227165, Int.ofNat 169191767393973, Int.ofNat 27811409039959, Int.negSucc 177596508172431, Int.ofNat 129558558222328, Int.ofNat 28464781471688,
    Int.negSucc 140760284007287, Int.ofNat 86553113308473, Int.ofNat 74929511829403, Int.negSucc 111606450254479, Int.negSucc 13345510495832, Int.ofNat 83163589105497, Int.negSucc 15731347141182, Int.negSucc 44962491048023,
    Int.ofNat 19799097411155, Int.ofNat 17379302794582, Int.negSucc 13255175456897, Int.negSucc 3370879627075, Int.ofNat 5533402975232, Int.negSucc 772390719143, Int.negSucc 1018294880487, Int.ofNat 573851514506,
    Int.negSucc 137400962323, Int.negSucc 39106652252, Int.ofNat 66277608966, Int.negSucc 20969988084, Int.negSucc 1968626439, Int.ofNat 1225563869, Int.negSucc 538845302, Int.ofNat 434559524,
    Int.negSucc 68472399, Int.ofNat 732227, Int.negSucc 3906118, Int.negSucc 202794, Int.negSucc 3347, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77959652369092, Int.negSucc 144204433031965, Int.ofNat 127728665538372, Int.negSucc 86107474845154, Int.ofNat 40202008067933, Int.ofNat 33482496057171, Int.negSucc 106141969785036, Int.ofNat 202482678222707,
    Int.negSucc 280064385842910, Int.ofNat 360692014812745, Int.negSucc 389584664347841, Int.ofNat 385854022014058, Int.negSucc 303034934992326, Int.ofNat 169952967135458, Int.ofNat 11522487050335, Int.negSucc 192856380297429,
    Int.ofNat 310336941210343, Int.negSucc 336140829697476, Int.ofNat 219786333346482, Int.negSucc 33785159289581, Int.negSucc 170195073353910, Int.ofNat 273058140475370, Int.negSucc 216596417821149, Int.ofNat 53063420741298,
    Int.ofNat 144823099124807, Int.negSucc 217113256321351, Int.ofNat 129702627102309, Int.ofNat 38587777030594, Int.negSucc 177596508172431, Int.ofNat 136826403827364, Int.ofNat 31453603544504, Int.negSucc 136306637562667,
    Int.ofNat 100652211014851, Int.ofNat 43365304089766, Int.negSucc 131706689694654, Int.ofNat 29742145708518, Int.ofNat 95230407797295, Int.negSucc 50550971675593, Int.negSucc 46680991986997, Int.ofNat 39139818769889,
    Int.ofNat 13930833781032, Int.negSucc 20357069935215, Int.ofNat 121989212554, Int.ofNat 6604190849830, Int.negSucc 2408188748816, Int.negSucc 559086682907, Int.ofNat 907409965693, Int.negSucc 425370122077,
    Int.negSucc 23664326148, Int.ofNat 115871305304, Int.negSucc 32848587238, Int.negSucc 2267742717, Int.ofNat 413633696, Int.negSucc 797633114, Int.ofNat 813894618, Int.negSucc 111493405,
    Int.ofNat 2594438, Int.negSucc 7791919, Int.negSucc 412582, Int.negSucc 6926, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 152314431280777, Int.negSucc 304613375246091, Int.ofNat 313847829106220, Int.negSucc 321655621424950, Int.ofNat 332344966521858, Int.negSucc 337059342376268, Int.ofNat 331333900737448, Int.negSucc 312359644083210,
    Int.ofNat 265146691812518, Int.negSucc 200228730816060, Int.ofNat 96401108890949, Int.ofNat 12715304695839, Int.negSucc 143425567254026, Int.ofNat 237902856206474, Int.negSucc 301380762901530, Int.ofNat 282014585832517,
    Int.negSucc 190767695113030, Int.ofNat 42004614906446, Int.ofNat 127821120761681, Int.negSucc 228596497277461, Int.ofNat 244648100870213, Int.negSucc 130558723687567, Int.negSucc 36255853080745, Int.ofNat 168012990001587,
    Int.negSucc 202993967462841, Int.ofNat 85910082851439, Int.ofNat 67220472511544, Int.negSucc 160870266790007, Int.ofNat 129558558222328, Int.ofNat 31453603544504, Int.negSucc 134470048454702, Int.ofNat 93198962653625,
    Int.ofNat 22067413115231, Int.negSucc 117641072163515, Int.ofNat 63309759092456, Int.ofNat 76427144810278, Int.negSucc 78026077277478, Int.negSucc 28064264779488, Int.ofNat 52716887672475, Int.ofNat 107840933331,
    Int.negSucc 23336146900045, Int.ofNat 7612071270536, Int.ofNat 5360933180395, Int.negSucc 5077278717302, Int.ofNat 812151874109, Int.ofNat 1364328452429, Int.negSucc 933995309528, Int.negSucc 641133651,
    Int.ofNat 189599066719, Int.negSucc 44542235346, Int.negSucc 2243038886, Int.negSucc 2056176180, Int.negSucc 1148757622, Int.ofNat 1444574562, Int.negSucc 170362866, Int.ofNat 6783066,
    Int.negSucc 14769843, Int.negSucc 797659, Int.negSucc 13622, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 72225001441800, Int.ofNat 132364563308009, Int.negSucc 127905027144507, Int.ofNat 98863899311228, Int.negSucc 75325899066957, Int.ofNat 27416101350711, Int.ofNat 17356521680257, Int.negSucc 81176788598421,
    Int.ofNat 140426538908901, Int.negSucc 201793261592487, Int.ofNat 249247442187859, Int.negSucc 268218731108600, Int.ofNat 259933943784261, Int.negSucc 194559022820320, Int.ofNat 106047621963285, Int.ofNat 28369755279569,
    Int.negSucc 139681754276039, Int.ofNat 226074727728486, Int.negSucc 231215520293364, Int.ofNat 150678493513363, Int.negSucc 23138412969068, Int.negSucc 128233222311713, Int.ofNat 190546828118607, Int.negSucc 164421076278827,
    Int.ofNat 42194465187122, Int.ofNat 107144071647911, Int.negSucc 155043930176283, Int.ofNat 107852316709243, Int.ofNat 28464781471688, Int.negSucc 136306637562667, Int.ofNat 93198962653625, Int.ofNat 15181228472752,
    Int.negSucc 97010321626218, Int.ofNat 80858345887244, Int.ofNat 39529972341046, Int.negSucc 91402856894282, Int.ofNat 8154233139155, Int.ofNat 55456837743288, Int.negSucc 24439855897928, Int.negSucc 19362515516665,
    Int.ofNat 19559006533936, Int.ofNat 640793538278, Int.negSucc 8941832207331, Int.ofNat 3430622496607, Int.ofNat 1983816139636, Int.negSucc 1723184805333, Int.ofNat 17212409553, Int.ofNat 291817777655,
    Int.negSucc 51102514707, Int.negSucc 1583045066, Int.negSucc 7356951739, Int.negSucc 1624047856, Int.ofNat 2433297586, Int.negSucc 243824762, Int.ofNat 15121565, Int.negSucc 26624484,
    Int.negSucc 1466665, Int.negSucc 25487, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 99192296813285, Int.ofNat 208280872665821, Int.negSucc 205412462843878, Int.ofNat 221662035376402, Int.negSucc 221375467672146, Int.ofNat 237571666256465, Int.negSucc 229729363999737, Int.ofNat 232664717929356,
    Int.negSucc 202242141039486, Int.ofNat 174598824922572, Int.negSucc 109517846609003, Int.ofNat 42831809194790, Int.ofNat 46862012490698, Int.negSucc 129056834289698, Int.ofNat 192247245748226, Int.negSucc 225826125062086,
    Int.ofNat 192285689006745, Int.negSucc 124909899595734, Int.negSucc 2027949275475, Int.ofNat 110897730462179, Int.negSucc 187665058658655, Int.ofNat 184881394108525, Int.negSucc 87247829125315, Int.negSucc 31940194819109,
    Int.ofNat 147777681942529, Int.negSucc 158665527399183, Int.ofNat 68064918546208, Int.ofNat 49824920657663, Int.negSucc 140760284007287, Int.ofNat 100652211014851, Int.ofNat 22067413115231, Int.negSucc 97010321626218,
    Int.ofNat 85692120610520, Int.ofNat 10624052472400, Int.negSucc 93751925796583, Int.ofNat 48637204374318, Int.ofNat 48436437549318, Int.negSucc 55372825864613, Int.negSucc 8319953144855, Int.ofNat 35081295686865,
    Int.negSucc 7833582382464, Int.negSucc 13937343387495, Int.ofNat 7420092649639, Int.ofNat 2799351486325, Int.negSucc 2818939634075, Int.ofNat 9556993927, Int.ofNat 423941213790, Int.negSucc 45699913483,
    Int.ofNat 111035378, Int.negSucc 16866471019, Int.negSucc 2268460616, Int.ofNat 3894759684, Int.negSucc 325932316, Int.ofNat 30169719, Int.negSucc 45673817, Int.negSucc 2566663,
    Int.negSucc 45398, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48486834745849, Int.negSucc 92527251645836, Int.ofNat 86193576224777, Int.negSucc 71408152190298, Int.ofNat 51951147973550, Int.negSucc 26048835145869, Int.negSucc 8813869397659, Int.ofNat 44479087791300,
    Int.negSucc 91837033118235, Int.ofNat 127893118604783, Int.negSucc 172407008141041, Int.ofNat 186704495363259, Int.negSucc 198435772174377, Int.ofNat 163312320582827, Int.negSucc 115139328373600, Int.ofNat 28451767564409,
    Int.ofNat 62150696656664, Int.negSucc 139692120802753, Int.ofNat 187998044254038, Int.negSucc 161973480184624, Int.ofNat 95235448865084, Int.ofNat 24783508405757, Int.negSucc 124830028503407, Int.ofNat 162570939119913,
    Int.negSucc 126772644919643, Int.ofNat 5111734500621, Int.ofNat 101559698201375, Int.negSucc 139644219650455, Int.ofNat 86553113308473, Int.ofNat 43365304089766, Int.negSucc 117641072163515, Int.ofNat 80858345887244,
    Int.ofNat 10624052472400, Int.negSucc 93148002143886, Int.ofNat 75307056484027, Int.ofNat 38597932450541, Int.negSucc 84299127073227, Int.ofNat 6370229575353, Int.ofNat 51732035934895, Int.negSucc 18963442070600,
    Int.negSucc 19655904725551, Int.ofNat 12546100880407, Int.ofNat 3809935315579, Int.negSucc 4189122458715, Int.negSucc 45125309379, Int.ofNat 582863797593, Int.negSucc 21227178210, Int.ofNat 3252549801,
    Int.negSucc 31880219731, Int.negSucc 3137001633, Int.ofNat 5930235911, Int.negSucc 405206570, Int.ofNat 55088377, Int.negSucc 74612083, Int.negSucc 4277772, Int.negSucc 77040,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 69381827804884, Int.negSucc 147462205142595, Int.ofNat 143052678172504, Int.negSucc 155004675387088, Int.ofNat 152838897944392, Int.negSucc 163477448393521, Int.ofNat 158174212154696, Int.negSucc 158730196753360,
    Int.ofNat 141840736066131, Int.negSucc 120824416827717, Int.ofNat 84559696693965, Int.negSucc 35254482905216, Int.negSucc 17466468155488, Int.ofNat 82387984589194, Int.negSucc 125638343509471, Int.ofNat 164211930004496,
    Int.negSucc 154511080750528, Int.ofNat 119382010446226, Int.negSucc 42877108142238, Int.negSucc 50216251002844, Int.ofNat 120483972515474, Int.negSucc 160935784613390, Int.ofNat 119433316945918, Int.negSucc 34727427068491,
    Int.negSucc 68728724408996, Int.ofNat 142733165520560, Int.negSucc 115663792491696, Int.ofNat 31483539121895, Int.ofNat 74929511829403, Int.negSucc 131706689694654, Int.ofNat 63309759092456, Int.ofNat 39529972341046,
    Int.negSucc 93751925796583, Int.ofNat 75307056484027, Int.ofNat 34119128368596, Int.negSucc 101848625836808, Int.ofNat 18894376580396, Int.ofNat 65952265466956, Int.negSucc 30320246942657, Int.negSucc 25323884871974,
    Int.ofNat 18161790552117, Int.ofNat 4949796157805, Int.negSucc 5729011402528, Int.negSucc 159183411899, Int.ofNat 760050058155, Int.ofNat 27082290118, Int.ofNat 8133144721, Int.negSucc 53179708594,
    Int.negSucc 4281781232, Int.ofNat 8597713393, Int.negSucc 465475873, Int.ofNat 93193633, Int.negSucc 116131969, Int.negSucc 6794110, Int.negSucc 124624, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24521644240505, Int.ofNat 53299515487151, Int.negSucc 42028417931601, Int.ofNat 39502338557765, Int.negSucc 20067422581135, Int.ofNat 10231301484202, Int.ofNat 18087223229922, Int.negSucc 34854938924586,
    Int.ofNat 69262531565748, Int.negSucc 88501919023401, Int.ofNat 118530767195461, Int.negSucc 128649105080508, Int.ofNat 134884552393120, Int.negSucc 119598738035281, Int.ofNat 83575967634990, Int.negSucc 36993103515319,
    Int.negSucc 33112882404659, Int.ofNat 83575824413827, Int.negSucc 132354227371985, Int.ofNat 130356874676545, Int.negSucc 92987758272843, Int.ofNat 23082447007428, Int.ofNat 70219251338709, Int.negSucc 115581643752569,
    Int.ofNat 124629861248180, Int.negSucc 58719958091850, Int.negSucc 43920582473801, Int.ofNat 100362163568707, Int.negSucc 111606450254479, Int.ofNat 29742145708518, Int.ofNat 76427144810278, Int.negSucc 91402856894282,
    Int.ofNat 48637204374318, Int.ofNat 38597932450541, Int.negSucc 101848625836808, Int.ofNat 23808173570575, Int.ofNat 74179492491439, Int.negSucc 38854019067452, Int.negSucc 29936098578884, Int.ofNat 23302949591511,
    Int.ofNat 6076724149761, Int.negSucc 7265783667347, Int.negSucc 325905288467, Int.ofNat 941763347407, Int.ofNat 98807278542, Int.ofNat 14748796332, Int.negSucc 80551264215, Int.negSucc 5728460464,
    Int.ofNat 11878787509, Int.negSucc 488953017, Int.ofNat 147162474, Int.negSucc 172310633, Int.negSucc 10288223, Int.negSucc 192277, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 48072106604833, Int.ofNat 98058264086718, Int.negSucc 98397918091738, Int.ofNat 101206937035022, Int.negSucc 103282676449285, Int.ofNat 103605072283884, Int.negSucc 104828856896574, Int.ofNat 97146344925767,
    Int.negSucc 92864801866180, Int.ofNat 70774277287834, Int.negSucc 55955454505910, Int.ofNat 16780288178243, Int.ofNat 8930435726422, Int.negSucc 55750512836539, Int.ofNat 80875742790434, Int.negSucc 108062053421351,
    Int.ofNat 109233449094479, Int.negSucc 84938405662974, Int.ofNat 48086045146380, Int.ofNat 22300928916627, Int.negSucc 67246275905479, Int.ofNat 111075898072531, Int.negSucc 101168645626806, Int.ofNat 48071327141572,
    Int.ofNat 14194567179551, Int.negSucc 93237455690214, Int.ofNat 98485217435978, Int.negSucc 56257400593797, Int.negSucc 13345510495832, Int.ofNat 95230407797295, Int.negSucc 78026077277478, Int.ofNat 8154233139155,
    Int.ofNat 48436437549318, Int.negSucc 84299127073227, Int.ofNat 18894376580396, Int.ofNat 74179492491439, Int.negSucc 42027199595464, Int.negSucc 32535455815782, Int.ofNat 26929592611651, Int.ofNat 6995315012707,
    Int.negSucc 8585851049384, Int.negSucc 515863118731, Int.ofNat 1110611109767, Int.ofNat 186512863574, Int.ofNat 22652119800, Int.negSucc 112418798693, Int.negSucc 7447376753, Int.ofNat 15651180988,
    Int.negSucc 461307053, Int.ofNat 217981225, Int.negSucc 243826205, Int.negSucc 14860767, Int.negSucc 283075, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9456903402594, Int.negSucc 27833860267431, Int.ofNat 14647695137862, Int.negSucc 19114761732789, Int.ofNat 1515794658622, Int.negSucc 901197736279, Int.negSucc 20665140918781, Int.ofNat 26674486946008,
    Int.negSucc 49411772804950, Int.ofNat 59135470417679, Int.negSucc 75847593599066, Int.ofNat 83704717498037, Int.negSucc 82707850651228, Int.ofNat 79634419988136, Int.negSucc 50939422440239, Int.ofNat 31065391614387,
    Int.ofNat 18915325051688, Int.negSucc 45912795711558, Int.ofNat 82124441787218, Int.negSucc 88167523105926, Int.ofNat 66807186207783, Int.negSucc 35070186800559, Int.negSucc 32879137457405, Int.ofNat 64986863248687,
    Int.negSucc 87333312999499, Int.ofNat 62658578277403, Int.ofNat 7282570736621, Int.negSucc 48745473673707, Int.ofNat 83163589105497, Int.negSucc 50550971675593, Int.negSucc 28064264779488, Int.ofNat 55456837743288,
    Int.negSucc 55372825864613, Int.ofNat 6370229575353, Int.ofNat 65952265466956, Int.negSucc 38854019067452, Int.negSucc 32535455815782, Int.ofNat 28239076052983, Int.ofNat 7514105363895, Int.negSucc 9480536864828,
    Int.negSucc 683336168533, Int.ofNat 1248183106541, Int.ofNat 276131267794, Int.ofNat 30913960458, Int.negSucc 145773172403, Int.negSucc 9330800911, Int.ofNat 19677415535, Int.negSucc 377428352,
    Int.ofNat 303887687, Int.negSucc 329171169, Int.negSucc 20483760, Int.negSucc 397836, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30889734059716, Int.negSucc 59787867604394, Int.ofNat 62905404799138, Int.negSucc 60753168875601, Int.ofNat 65192790518426, Int.negSucc 60533850988906, Int.ofNat 65221198644202, Int.negSucc 54800137901122,
    Int.ofNat 57267246690297, Int.negSucc 37906319310200, Int.ofNat 34950759691412, Int.negSucc 6295121906302, Int.negSucc 3619648262437, Int.ofNat 34667321302429, Int.negSucc 47485260768757, Int.ofNat 64246323725405,
    Int.negSucc 68778609096772, Int.ofNat 52634377820237, Int.negSucc 38770894497597, Int.negSucc 7527410895957, Int.ofNat 30983796259447, Int.negSucc 64561910289943, Int.ofNat 67109120365109, Int.negSucc 39528868295710,
    Int.ofNat 10605127848822, Int.ofNat 46794052239245, Int.negSucc 60051318032909, Int.ofNat 47727698652439, Int.negSucc 15731347141182, Int.negSucc 46680991986997, Int.ofNat 52716887672475, Int.negSucc 24439855897928,
    Int.negSucc 8319953144855, Int.ofNat 51732035934895, Int.negSucc 30320246942657, Int.negSucc 29936098578884, Int.ofNat 26929592611651, Int.ofNat 7514105363895, Int.negSucc 9797398913587, Int.negSucc 781744902673,
    Int.ofNat 1338214924133, Int.ofNat 349997738442, Int.ofNat 38254957266, Int.negSucc 176521189619, Int.negSucc 11190065896, Int.ofNat 23618351389, Int.negSucc 245751000, Int.ofNat 399680341,
    Int.negSucc 424108808, Int.negSucc 26952316, Int.negSucc 533938, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3046244464401, Int.ofNat 14951733561399, Int.negSucc 3693029015080, Int.ofNat 9858790711534, Int.ofNat 3599314582222, Int.negSucc 685295980386, Int.ofNat 15648375303850, Int.negSucc 16504109375187,
    Int.ofNat 30833865501933, Int.negSucc 35089696910947, Int.ofNat 44274956535743, Int.negSucc 49538509978900, Int.ofNat 47006552843090, Int.negSucc 48588139645722, Int.ofNat 29346441279264, Int.negSucc 22877757483249,
    Int.negSucc 8663046473083, Int.ofNat 21163272216009, Int.negSucc 44883778835859, Int.ofNat 51341858408164, Int.negSucc 41558362640790, Int.ofNat 30299447295398, Int.ofNat 10359753259906, Int.negSucc 28367559169525,
    Int.ofNat 49344644514180, Int.negSucc 44739219462828, Int.ofNat 8647130878982, Int.ofNat 13630781655390, Int.negSucc 44962491048023, Int.ofNat 39139818769889, Int.ofNat 107840933331, Int.negSucc 19362515516665,
    Int.ofNat 35081295686865, Int.negSucc 18963442070600, Int.negSucc 25323884871974, Int.ofNat 23302949591511, Int.ofNat 6995315012707, Int.negSucc 9480536864828, Int.negSucc 781744902673, Int.ofNat 1369548412950,
    Int.ofNat 391819340527, Int.ofNat 43342161639, Int.negSucc 200243000452, Int.negSucc 12781641406, Int.ofNat 27074613013, Int.negSucc 88934998, Int.ofNat 496774235, Int.negSucc 521632537,
    Int.negSucc 33863167, Int.negSucc 684536, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 17905115621851, Int.ofNat 33791069030802, Int.negSucc 36406980773236, Int.ofNat 34047297889328, Int.negSucc 37612054727799, Int.ofNat 33448822639795, Int.negSucc 37601088422001, Int.ofNat 29804736059621,
    Int.negSucc 33337492546534, Int.ofNat 20338408502978, Int.negSucc 21399611273605, Int.ofNat 3389628637928, Int.negSucc 530944679607, Int.negSucc 18313013389049, Int.ofNat 24136518112415, Int.negSucc 34578344430700,
    Int.ofNat 38571400795171, Int.negSucc 30460243482600, Int.ofNat 26616042252070, Int.negSucc 701556600816, Int.negSucc 10048905410445, Int.ofNat 31857447811350, Int.negSucc 36891482004529, Int.ofNat 26575947309362,
    Int.negSucc 15998820127794, Int.negSucc 16694069031663, Int.ofNat 27503683644418, Int.negSucc 29708421908791, Int.ofNat 19799097411155, Int.ofNat 13930833781032, Int.negSucc 23336146900045, Int.ofNat 19559006533936,
    Int.negSucc 7833582382464, Int.negSucc 19655904725551, Int.ofNat 18161790552117, Int.ofNat 6076724149761, Int.negSucc 8585851049384, Int.negSucc 683336168533, Int.ofNat 1338214924133, Int.ofNat 391819340527,
    Int.ofNat 45163829105, Int.negSucc 213183512732, Int.negSucc 13860002705, Int.ofNat 29650599337, Int.ofNat 60287509, Int.ofNat 584224448, Int.negSucc 612603261, Int.negSucc 40635800,
    Int.negSucc 838556, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1346919687825, Int.negSucc 8918247619936, Int.ofNat 1431548155453, Int.negSucc 6208862015962, Int.negSucc 2385437913111, Int.negSucc 597565534002, Int.negSucc 8645535230639, Int.ofNat 7859295627482,
    Int.negSucc 16497772281281, Int.ofNat 17967553190958, Int.negSucc 23520162924456, Int.ofNat 26347550362910, Int.negSucc 25335587246835, Int.ofNat 27311745868194, Int.negSucc 17125933125453, Int.ofNat 15615263004099,
    Int.ofNat 1632205897165, Int.negSucc 6966983179523, Int.ofNat 21246636456995, Int.negSucc 25847505091869, Int.ofNat 23559646183543, Int.negSucc 20829270026665, Int.ofNat 757025074473, Int.ofNat 7967504963924,
    Int.negSucc 22772049387529, Int.ofNat 24864786572713, Int.negSucc 11374950470446, Int.ofNat 2216579828333, Int.ofNat 17379302794582, Int.negSucc 20357069935215, Int.ofNat 7612071270536, Int.ofNat 640793538278,
    Int.negSucc 13937343387495, Int.ofNat 12546100880407, Int.ofNat 4949796157805, Int.negSucc 7265783667347, Int.negSucc 515863118731, Int.ofNat 1248183106541, Int.ofNat 349997738442, Int.ofNat 43342161639,
    Int.negSucc 213183512732, Int.negSucc 14242064516, Int.ofNat 31027582471, Int.ofNat 167465770, Int.ofNat 650635841, Int.negSucc 687060129, Int.negSucc 46582503, Int.negSucc 981725,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9391698908600, Int.negSucc 17962870997340, Int.ofNat 19135424108223, Int.negSucc 18118178381054, Int.ofNat 19903734212294, Int.negSucc 17883975363937, Int.ofNat 20187462848145, Int.negSucc 16186938094139,
    Int.ofNat 18467327466280, Int.negSucc 11652482204816, Int.ofNat 12958377131398, Int.negSucc 3376952927300, Int.ofNat 2763389963447, Int.ofNat 7578972686077, Int.negSucc 10117467418148, Int.ofNat 16693902231125,
    Int.negSucc 19295605050361, Int.ofNat 16845147867577, Int.negSucc 16389590992718, Int.ofNat 4289674914365, Int.ofNat 238476473222, Int.negSucc 12661955306356, Int.ofNat 16775235023389, Int.negSucc 15367185427251,
    Int.ofNat 12867369287218, Int.ofNat 1997173192353, Int.negSucc 8210796221719, Int.ofNat 13955444160326, Int.negSucc 13255175456897, Int.ofNat 121989212554, Int.ofNat 5360933180395, Int.negSucc 8941832207331,
    Int.ofNat 7420092649639, Int.ofNat 3809935315579, Int.negSucc 5729011402528, Int.negSucc 325905288467, Int.ofNat 1110611109767, Int.ofNat 276131267794, Int.ofNat 38254957266, Int.negSucc 200243000452,
    Int.negSucc 13860002705, Int.ofNat 31027582471, Int.ofNat 206443527, Int.ofNat 686533945, Int.negSucc 735975260, Int.negSucc 51018932, Int.negSucc 1098597, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1228209051812, Int.ofNat 5866856602991, Int.negSucc 1829906902556, Int.ofNat 4547479441032, Int.ofNat 73693766619, Int.ofNat 1785755007147, Int.ofNat 3233725657947, Int.negSucc 2461516663708,
    Int.ofNat 7308121137664, Int.negSucc 7740881705160, Int.ofNat 11237060041109, Int.negSucc 12578764278353, Int.ofNat 13010152399987, Int.negSucc 14303331826193, Int.ofNat 10218855509689, Int.negSucc 10083522366096,
    Int.ofNat 2029225692853, Int.ofNat 212580962887, Int.negSucc 8049467100499, Int.ofNat 10909275622315, Int.negSucc 12038777279972, Int.ofNat 12244247073669, Int.negSucc 4407505156326, Int.ofNat 831402315265,
    Int.ofNat 7615578196778, Int.negSucc 10546531482302, Int.ofNat 7942256477817, Int.negSucc 5630232315277, Int.negSucc 3370879627075, Int.ofNat 6604190849830, Int.negSucc 5077278717302, Int.ofNat 3430622496607,
    Int.ofNat 2799351486325, Int.negSucc 4189122458715, Int.negSucc 159183411899, Int.ofNat 941763347407, Int.ofNat 186512863574, Int.ofNat 30913960458, Int.negSucc 176521189619, Int.negSucc 12781641406,
    Int.ofNat 29650599337, Int.ofNat 167465770, Int.ofNat 686533945, Int.negSucc 753036301, Int.negSucc 53391905, Int.negSucc 1175243, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4501700686478, Int.ofNat 8977110648612, Int.negSucc 9231184873905, Int.ofNat 9166764543805, Int.negSucc 9784803451968, Int.ofNat 9292298901483, Int.negSucc 10251317459652, Int.ofNat 8841491281267,
    Int.negSucc 9909259631523, Int.ofNat 7119114778306, Int.negSucc 7844517933333, Int.ofNat 3554226293769, Int.negSucc 3416310416311, Int.negSucc 1653778566446, Int.ofNat 2843375923577, Int.negSucc 6783036577138,
    Int.ofNat 8375172646284, Int.negSucc 8648016256785, Int.ofNat 9163624027025, Int.negSucc 4738763912863, Int.ofNat 3108665093632, Int.ofNat 2963982851586, Int.negSucc 5531688822582, Int.ofNat 7110753015509,
    Int.negSucc 7518095433423, Int.ofNat 2559059835740, Int.negSucc 79993753178, Int.negSucc 4061772599319, Int.ofNat 5533402975232, Int.negSucc 2408188748816, Int.ofNat 812151874109, Int.ofNat 1983816139636,
    Int.negSucc 2818939634075, Int.negSucc 45125309379, Int.ofNat 760050058155, Int.ofNat 98807278542, Int.ofNat 22652119800, Int.negSucc 145773172403, Int.negSucc 11190065896, Int.ofNat 27074613013,
    Int.ofNat 60287509, Int.ofNat 650635841, Int.negSucc 735975260, Int.negSucc 53391905, Int.negSucc 1201953, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1314873165078, Int.negSucc 4155617438723, Int.ofNat 2342478791672, Int.negSucc 3572259703890, Int.ofNat 1454571701086, Int.negSucc 2319568260466, Int.negSucc 72196890310, Int.negSucc 311438886900,
    Int.negSucc 2164949628618, Int.ofNat 2353411041547, Int.negSucc 4448449290854, Int.ofNat 5134065789735, Int.negSucc 6085865420803, Int.ofNat 6883298862659, Int.negSucc 5901669666770, Int.ofNat 6143081353844,
    Int.negSucc 3099468426175, Int.ofNat 2253278654216, Int.ofNat 1506483073530, Int.negSucc 3112734539225, Int.ofNat 4907265601818, Int.negSucc 5859351607922, Int.ofNat 3886035171520, Int.negSucc 2968679896779,
    Int.negSucc 729192632798, Int.ofNat 2544527474929, Int.negSucc 3262229181513, Int.ofNat 3517525316206, Int.negSucc 772390719143, Int.negSucc 559086682907, Int.ofNat 1364328452429, Int.negSucc 1723184805333,
    Int.ofNat 9556993927, Int.ofNat 582863797593, Int.ofNat 27082290118, Int.ofNat 14748796332, Int.negSucc 112418798693, Int.negSucc 9330800911, Int.ofNat 23618351389, Int.negSucc 88934998,
    Int.ofNat 584224448, Int.negSucc 687060129, Int.negSucc 51018932, Int.negSucc 1175243, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1869651793796, Int.negSucc 3949928583210, Int.ofNat 3894364159839, Int.negSucc 4151841814978, Int.ofNat 4307975286548, Int.negSucc 4448618421088, Int.ofNat 4809652842095, Int.negSucc 4611919179287,
    Int.ofNat 5080521215992, Int.negSucc 4298383532875, Int.ofNat 4668428433513, Int.negSucc 3144294237839, Int.ofNat 3143313607154, Int.negSucc 1016177879406, Int.ofNat 464105359529, Int.ofNat 1623567144644,
    Int.negSucc 2564897446419, Int.ofNat 3544208301260, Int.negSucc 4251408956581, Int.ofNat 3315721022554, Int.negSucc 3071223310935, Int.ofNat 775631929518, Int.ofNat 381048768393, Int.negSucc 1919040514678,
    Int.ofNat 2819168388530, Int.negSucc 2000405951947, Int.ofNat 1604040972109, Int.ofNat 87958171297, Int.negSucc 1018294880487, Int.ofNat 907409965693, Int.negSucc 933995309528, Int.ofNat 17212409553,
    Int.ofNat 423941213790, Int.negSucc 21227178210, Int.ofNat 8133144721, Int.negSucc 80551264215, Int.negSucc 7447376753, Int.ofNat 19677415535, Int.negSucc 245751000, Int.ofNat 496774235,
    Int.negSucc 612603261, Int.negSucc 46582503, Int.negSucc 1098597, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1204096330119, Int.ofNat 2977168884641, Int.negSucc 2301525538997, Int.ofNat 2769777572312, Int.negSucc 1958359269182, Int.ofNat 2295865250568, Int.negSucc 1324169369832, Int.ofNat 1468553284421,
    Int.negSucc 362119661752, Int.ofNat 247159042212, Int.ofNat 860361466310, Int.negSucc 1243687120493, Int.ofNat 2071913953189, Int.negSucc 2596976475090, Int.ofNat 2771778269399, Int.negSucc 3145860584399,
    Int.ofNat 2422374899095, Int.negSucc 2310223079161, Int.ofNat 922571139060, Int.negSucc 255442976084, Int.negSucc 934939312165, Int.ofNat 1702768184892, Int.negSucc 1748279939072, Int.ofNat 1907559343495,
    Int.negSucc 885143054231, Int.ofNat 308693028714, Int.ofNat 432568882689, Int.negSucc 950157988217, Int.ofNat 573851514506, Int.negSucc 425370122077, Int.negSucc 641133651, Int.ofNat 291817777655,
    Int.negSucc 45699913483, Int.ofNat 3252549801, Int.negSucc 53179708594, Int.negSucc 5728460464, Int.ofNat 15651180988, Int.negSucc 377428352, Int.ofNat 399680341, Int.negSucc 521632537,
    Int.negSucc 40635800, Int.negSucc 981725, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 440384177838, Int.ofNat 1063426115130, Int.negSucc 979331679887, Int.ofNat 1224429745455, Int.negSucc 1260494493951, Int.ofNat 1512766632803, Int.negSucc 1670957559389, Int.ofNat 1847557432107,
    Int.negSucc 2095169956985, Int.ofNat 2085684580342, Int.negSucc 2338548531203, Int.ofNat 2032339115190, Int.negSucc 2157069698349, Int.ofNat 1514100802274, Int.negSucc 1378577007434, Int.ofNat 528769917690,
    Int.negSucc 110212274784, Int.negSucc 602307976482, Int.ofNat 1113850201453, Int.negSucc 1279173251530, Int.ofNat 1530572917361, Int.negSucc 1044701854510, Int.ofNat 818557152680, Int.negSucc 155239054350,
    Int.negSucc 311944811247, Int.ofNat 476892489462, Int.negSucc 671574327729, Int.ofNat 333894604460, Int.negSucc 137400962323, Int.negSucc 23664326148, Int.ofNat 189599066719, Int.negSucc 51102514707,
    Int.ofNat 111035378, Int.negSucc 31880219731, Int.negSucc 4281781232, Int.ofNat 11878787509, Int.negSucc 461307053, Int.ofNat 303887687, Int.negSucc 424108808, Int.negSucc 33863167,
    Int.negSucc 838556, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 788942665218, Int.negSucc 1753870677491, Int.ofNat 1562561588795, Int.negSucc 1728827452707, Int.ofNat 1501683378994, Int.negSucc 1644580177640, Int.ofNat 1354157024595, Int.negSucc 1440331727660,
    Int.ofNat 1066643227660, Int.negSucc 1050860020287, Int.ofNat 604303233579, Int.negSucc 451779486220, Int.negSucc 1039298472, Int.ofNat 277458075978, Int.negSucc 606499049174, Int.ofNat 912906560080,
    Int.negSucc 970858783425, Int.ofNat 1145953324334, Int.negSucc 882402927733, Int.ofNat 797330200946, Int.negSucc 372207959316, Int.ofNat 75303579905, Int.ofNat 192366170366, Int.negSucc 451749102962,
    Int.ofNat 379120033395, Int.negSucc 381795642929, Int.ofNat 168572787300, Int.negSucc 516449718, Int.negSucc 39106652252, Int.ofNat 115871305304, Int.negSucc 44542235346, Int.negSucc 1583045066,
    Int.negSucc 16866471019, Int.negSucc 3137001633, Int.ofNat 8597713393, Int.negSucc 488953017, Int.ofNat 217981225, Int.negSucc 329171169, Int.negSucc 26952316, Int.negSucc 684536,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 205700675849, Int.ofNat 312562774714, Int.negSucc 365772672681, Int.ofNat 230085652040, Int.negSucc 228465374383, Int.ofNat 67008359686, Int.negSucc 2928551220, Int.negSucc 165039146431,
    Int.ofNat 290344250678, Int.negSucc 431499831879, Int.ofNat 596946085720, Int.negSucc 664186709405, Int.ofNat 820650347299, Int.negSucc 768016719598, Int.ofNat 845492686921, Int.negSucc 661471880863,
    Int.ofNat 603493440742, Int.negSucc 347346980665, Int.ofNat 164820587786, Int.ofNat 36592719649, Int.negSucc 238392304188, Int.ofNat 272637781416, Int.negSucc 355332913708, Int.ofNat 242627871233,
    Int.negSucc 169123163680, Int.ofNat 64219887116, Int.ofNat 46990305630, Int.negSucc 43005119172, Int.ofNat 66277608966, Int.negSucc 32848587238, Int.negSucc 2243038886, Int.negSucc 7356951739,
    Int.negSucc 2268460616, Int.ofNat 5930235911, Int.negSucc 465475873, Int.ofNat 147162474, Int.negSucc 243826205, Int.negSucc 20483760, Int.negSucc 533938, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 242483952026, Int.ofNat 527563273367, Int.negSucc 499366478042, Int.ofNat 559627518915, Int.negSucc 536782775441, Int.ofNat 610788053992, Int.negSucc 579572193047, Int.ofNat 654474000193,
    Int.negSucc 598736056393, Int.ofNat 652483507721, Int.negSucc 559131154052, Int.ofNat 565058066412, Int.negSucc 433664340943, Int.ofNat 373005536064, Int.negSucc 225981767976, Int.ofNat 106242406150,
    Int.ofNat 10781529694, Int.negSucc 144260949067, Int.ofNat 184096239808, Int.negSucc 263756356882, Int.ofNat 217904695101, Int.negSucc 203126442759, Int.ofNat 124161829041, Int.negSucc 46945298554,
    Int.ofNat 7436733151, Int.ofNat 50431295693, Int.negSucc 37629147870, Int.ofNat 35200778681, Int.negSucc 20969988084, Int.negSucc 2267742717, Int.negSucc 2056176180, Int.negSucc 1624047856,
    Int.ofNat 3894759684, Int.negSucc 405206570, Int.ofNat 93193633, Int.negSucc 172310633, Int.negSucc 14860767, Int.negSucc 397836, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 230100489805, Int.negSucc 421764498723, Int.ofNat 451865588794, Int.negSucc 405991403727, Int.ofNat 423831447847, Int.negSucc 369443699903, Int.ofNat 368401991492, Int.negSucc 304661579376,
    Int.ofNat 277654861170, Int.negSucc 207072051946, Int.ofNat 151076335041, Int.negSucc 82476939540, Int.ofNat 4427093320, Int.ofNat 46737989732, Int.negSucc 126287286332, Int.ofNat 143523331219,
    Int.negSucc 194986004014, Int.ofNat 172597149674, Int.negSucc 173749734355, Int.ofNat 127341731226, Int.negSucc 83786023176, Int.ofNat 44976535270, Int.ofNat 6723375131, Int.negSucc 16197341392,
    Int.ofNat 37802099096, Int.negSucc 27714510167, Int.ofNat 17115060723, Int.negSucc 11537817355, Int.negSucc 1968626439, Int.ofNat 413633696, Int.negSucc 1148757622, Int.ofNat 2433297586,
    Int.negSucc 325932316, Int.ofNat 55088377, Int.negSucc 116131969, Int.negSucc 10288223, Int.negSucc 283075, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49322926065, Int.ofNat 94122950894, Int.negSucc 89266008161, Int.ofNat 73702409176, Int.negSucc 61662625717, Int.ofNat 34321707895, Int.negSucc 18127148482, Int.negSucc 19647539341,
    Int.ofNat 35595871902, Int.negSucc 78859087692, Int.ofNat 88763430456, Int.negSucc 128192894447, Int.ofNat 126267019240, Int.negSucc 149851982550, Int.ofNat 133506643258, Int.negSucc 131913148479,
    Int.ofNat 105271439675, Int.negSucc 79302947757, Int.ofNat 53358364291, Int.negSucc 17539884181, Int.ofNat 3755185614, Int.ofNat 20992067336, Int.negSucc 20430970343, Int.ofNat 23319642584,
    Int.negSucc 17517132528, Int.ofNat 7402255877, Int.negSucc 5275762246, Int.negSucc 1552989186, Int.ofNat 1225563869, Int.negSucc 797633114, Int.ofNat 1444574562, Int.negSucc 243824762,
    Int.ofNat 30169719, Int.negSucc 74612083, Int.negSucc 6794110, Int.negSucc 192277, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42984143923, Int.ofNat 75367231655, Int.negSucc 89278766747, Int.ofNat 81668352778, Int.negSucc 97962844119, Int.ofNat 92032358793, Int.negSucc 108326359104, Int.ofNat 102098432111,
    Int.negSucc 114621646651, Int.ofNat 106025792869, Int.negSucc 110392840760, Int.ofNat 98222170054, Int.negSucc 91233879137, Int.ofNat 76253379962, Int.negSucc 58375985920, Int.ofNat 43758945224,
    Int.negSucc 20714714124, Int.ofNat 10750502890, Int.ofNat 8108175062, Int.negSucc 11025030345, Int.ofNat 18323648345, Int.negSucc 16064715480, Int.ofNat 12330715501, Int.negSucc 9482845558,
    Int.ofNat 2651203452, Int.negSucc 1762805169, Int.negSucc 1139861908, Int.ofNat 1224045019, Int.negSucc 538845302, Int.ofNat 813894618, Int.negSucc 170362866, Int.ofNat 15121565,
    Int.negSucc 45673817, Int.negSucc 4277772, Int.negSucc 124624, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40785758704, Int.negSucc 84642909761, Int.ofNat 80864262162, Int.negSucc 82610983505, Int.ofNat 78251455483, Int.negSucc 77604253946, Int.ofNat 72467511380, Int.negSucc 68211186130,
    Int.ofNat 62105557019, Int.negSucc 53486252346, Int.ofNat 46623867256, Int.negSucc 34139810116, Int.ofNat 27407463825, Int.negSucc 13365349187, Int.ofNat 8170966411, Int.ofNat 3667429986,
    Int.negSucc 6132053199, Int.ofNat 12252112011, Int.negSucc 11968235417, Int.ofNat 11493566201, Int.negSucc 9851964248, Int.ofNat 5581668595, Int.negSucc 4275471443, Int.ofNat 593831686,
    Int.negSucc 147041652, Int.negSucc 786445302, Int.ofNat 927695837, Int.negSucc 350955974, Int.ofNat 434559524, Int.negSucc 111493405, Int.ofNat 6783066, Int.negSucc 26624484,
    Int.negSucc 2566663, Int.negSucc 77040, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r0_e0_M : List (List Int) := bx_LHA_2_r0_e0_p0 ++ bx_LHA_2_r0_e0_p1 ++ bx_LHA_2_r0_e0_p2 ++ bx_LHA_2_r0_e0_p3 ++ bx_LHA_2_r0_e0_p4 ++ bx_LHA_2_r0_e0_p5 ++ bx_LHA_2_r0_e0_p6
private def bx_LHA_2_r0_e0 : List (List Int) × Nat := (bx_LHA_2_r0_e0_M, 521219921804)
private def bx_LHA_2_r0 : List (List (List Int) × Nat) := [bx_LHA_2_r0_e0]

private def bx_LHA_2_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 24855802998051950648, Int.negSucc 46493019362230522446, Int.ofNat 30735365312871051541, Int.ofNat 3499497534732354240, Int.negSucc 43890546890412554474, Int.ofNat 64902782744726702469, Int.negSucc 52532590511923589933, Int.ofNat 18316989558895560485,
    Int.ofNat 13072782173518321922, Int.negSucc 26010553754511369627, Int.ofNat 22266459116955570496, Int.negSucc 12496171442956912287, Int.ofNat 4844389781934276083, Int.negSucc 1251194507317250721, Int.ofNat 206390570712455453, Int.negSucc 42313607721282433,
    Int.ofNat 20576550130081171, Int.negSucc 1194364421963735, Int.negSucc 5684728937821977, Int.ofNat 1230591824613231, Int.ofNat 2166043715122669, Int.negSucc 905762844132567, Int.negSucc 819119902200042, Int.ofNat 566777214250395,
    Int.ofNat 293966431056900, Int.negSucc 340264117869207, Int.negSucc 88350200594983, Int.ofNat 205000425702569, Int.ofNat 1983416932228, Int.negSucc 129588994701163, Int.ofNat 30475890131622, Int.ofNat 88774460515146,
    Int.negSucc 31594129173439, Int.negSucc 65154600100878, Int.ofNat 19597638751242, Int.ofNat 48871483621689, Int.negSucc 8343338373034, Int.negSucc 35181778016750, Int.ofNat 2811963099333, Int.ofNat 23025574440155,
    Int.negSucc 1631570848185, Int.negSucc 13277310966781, Int.ofNat 1998574065645, Int.ofNat 6600080974983, Int.negSucc 2283655983338, Int.negSucc 2607842132786, Int.ofNat 2054247039106, Int.ofNat 406283776731,
    Int.negSucc 1298550568547, Int.ofNat 535039827573, Int.ofNat 341282977131, Int.negSucc 462724598452, Int.ofNat 158754561358, Int.ofNat 56293668503, Int.negSucc 92248799104, Int.ofNat 58065108383,
    Int.negSucc 19982616033, Int.negSucc 1727562451, Int.ofNat 6301324855, Int.negSucc 4678556871, Int.ofNat 2642197651, Int.negSucc 1115452664, Int.ofNat 411659811, Int.negSucc 135500864,
    Int.ofNat 37804030, Int.negSucc 9642862, Int.ofNat 2363879, Int.negSucc 408882, Int.ofNat 106212, Int.negSucc 9844, Int.ofNat 3416, Int.negSucc 106,
    Int.ofNat 76, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 46493019362230522446, Int.ofNat 84551780076824360993, Int.negSucc 49482277178236477675, Int.negSucc 19465110305328801346, Int.ofNat 95765195233206360604, Int.negSucc 130968010871118718359, Int.ofNat 101322319675666056318, Int.negSucc 31942826057875337155,
    Int.negSucc 28977900692650817746, Int.ofNat 52581899349562310023, Int.negSucc 43876049059968655461, Int.ofNat 24199276089241277612, Int.negSucc 9214015934398252340, Int.ofNat 2319753630019325633, Int.negSucc 367938697659034903, Int.ofNat 78036103943908061,
    Int.negSucc 39820925610535841, Int.ofNat 1610922492718968, Int.ofNat 11441507574091243, Int.negSucc 2258149061532439, Int.negSucc 4380962231174887, Int.ofNat 1733012405536523, Int.ofNat 1680227146991960, Int.negSucc 1112794701289153,
    Int.negSucc 607928656850469, Int.ofNat 680064364202965, Int.ofNat 179422210395783, Int.negSucc 403380052291917, Int.negSucc 9586232098227, Int.ofNat 252221394372712, Int.negSucc 50665180057437, Int.negSucc 181617264157283,
    Int.ofNat 56318409829129, Int.ofNat 139835648446436, Int.negSucc 39244124984125, Int.negSucc 102330261411082, Int.ofNat 22579590072322, Int.ofNat 68590482920145, Int.negSucc 14265632810254, Int.negSucc 42493379128265,
    Int.ofNat 11289472783531, Int.ofNat 24459552602717, Int.negSucc 9502093382037, Int.negSucc 12802973201465, Int.ofNat 7492979258996, Int.ofNat 5574972909953, Int.negSucc 5331490068273, Int.negSucc 1228364237016,
    Int.ofNat 2989991483782, Int.negSucc 826129203541, Int.negSucc 767506978345, Int.ofNat 830631206721, Int.negSucc 315834173857, Int.negSucc 87819227272, Int.ofNat 194853884677, Int.negSucc 119412814797,
    Int.ofNat 34731834207, Int.ofNat 2407868660, Int.negSucc 12163212782, Int.ofNat 9861963454, Int.negSucc 5043372314, Int.ofNat 2242876561, Int.negSucc 826611287, Int.ofNat 260450036,
    Int.negSucc 76108996, Int.ofNat 19463252, Int.negSucc 4171554, Int.ofNat 1026626, Int.negSucc 134147, Int.ofNat 39037, Int.negSucc 2273, Int.ofNat 1047,
    Int.negSucc 9, Int.ofNat 19, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30735365312871051541, Int.negSucc 49482277178236477675, Int.ofNat 9462285434665521912, Int.ofNat 55414819206612321241, Int.negSucc 115656818922272588201, Int.ofNat 130916990377945344081, Int.negSucc 88560983554973282998, Int.ofNat 18019661922317281819,
    Int.ofNat 36711155022966349742, Int.negSucc 53676457327613610112, Int.ofNat 41694655907879037752, Int.negSucc 21841248965407424292, Int.ofNat 7865486025600056168, Int.negSucc 1821921534885330870, Int.ofNat 252658460990952508, Int.negSucc 62752697305998262,
    Int.ofNat 36376526419463024, Int.ofNat 626708402227063, Int.negSucc 11584406295324589, Int.ofNat 1628422080528244, Int.ofNat 4531645503598787, Int.negSucc 1522897622638141, Int.negSucc 1767594672892160, Int.ofNat 1034069393551120,
    Int.ofNat 662635323175973, Int.negSucc 649034201048564, Int.negSucc 218371340285923, Int.ofNat 403000538720174, Int.ofNat 27381171245335, Int.negSucc 260594504849195, Int.ofNat 46490491645577, Int.ofNat 181000004575020,
    Int.negSucc 53142854828012, Int.negSucc 133205034590037, Int.ofNat 32072750741970, Int.ofNat 99509359102134, Int.negSucc 11938878292423, Int.negSucc 71359372868164, Int.ofNat 2700666671077, Int.ofNat 46706407998099,
    Int.negSucc 1589318403095, Int.negSucc 27061733303454, Int.ofNat 3109945135953, Int.ofNat 13595396197433, Int.negSucc 4149631373235, Int.negSucc 5500672472844, Int.ofNat 3960595444582, Int.ofNat 989620352442,
    Int.negSucc 2588721240564, Int.ofNat 993396013062, Int.ofNat 715701162467, Int.negSucc 916592867405, Int.ofNat 299846614371, Int.ofNat 122222960753, Int.negSucc 185082664645, Int.ofNat 113218906758,
    Int.negSucc 37789862718, Int.negSucc 4277845025, Int.ofNat 12731168586, Int.negSucc 9236438481, Int.ofNat 5157410522, Int.negSucc 2161778098, Int.ofNat 791345002, Int.negSucc 259088994,
    Int.ofNat 71842641, Int.negSucc 18178995, Int.ofNat 4448415, Int.negSucc 757504, Int.ofNat 197902, Int.negSucc 17777, Int.ofNat 6289, Int.negSucc 181,
    Int.ofNat 138, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3499497534732354240, Int.negSucc 19465110305328801346, Int.ofNat 55414819206612321241, Int.negSucc 102877846543287541422, Int.ofNat 133516280818872872024, Int.negSucc 120129676724198996278, Int.ofNat 63689876857123368898, Int.ofNat 3849213535821700770,
    Int.negSucc 46901930505133540729, Int.ofNat 53689343990654018469, Int.negSucc 37509007387527418297, Int.ofNat 18048517928826917324, Int.negSucc 5877461362644570103, Int.ofNat 1148549389310232762, Int.negSucc 116628863719130245, Int.ofNat 49198512667709463,
    Int.negSucc 31898499897007675, Int.negSucc 4031540179608985, Int.ofNat 11552809093902485, Int.negSucc 561722556382610, Int.negSucc 4696094201491525, Int.ofNat 1133084769680242, Int.ofNat 1912678693918257, Int.negSucc 901470353804967,
    Int.negSucc 748187289733776, Int.ofNat 609583831126013, Int.ofNat 260347959608763, Int.negSucc 385176162548861, Int.negSucc 56985878067467, Int.ofNat 253539278538246, Int.negSucc 21225546095823, Int.negSucc 188045221994289,
    Int.ofNat 36680594881313, Int.ofNat 145000230602193, Int.negSucc 25555043002233, Int.negSucc 104845211641619, Int.ofNat 13086882740638, Int.ofNat 69381809674929, Int.negSucc 8051644343609, Int.negSucc 42713378362838,
    Int.ofNat 7601065718453, Int.ofNat 24688784970476, Int.negSucc 7566039596280, Int.negSucc 13140627922823, Int.ofNat 6624976137620, Int.ofNat 5935427435189, Int.negSucc 5049303423695, Int.negSucc 1507058564044,
    Int.ofNat 2990148802975, Int.negSucc 691254819743, Int.negSucc 843906533563, Int.ofNat 814323185228, Int.negSucc 275879718928, Int.negSucc 106118445348, Int.ofNat 194520401196, Int.negSucc 114056712909,
    Int.ofNat 30535521643, Int.ofNat 4180536425, Int.negSucc 12334198763, Int.ofNat 9605225892, Int.negSucc 4807550301, Int.ofNat 2099726872, Int.negSucc 765234219, Int.ofNat 237608691,
    Int.negSucc 68580558, Int.ofNat 17389584, Int.negSucc 3643630, Int.ofNat 899745, Int.negSucc 112390, Int.ofNat 33483, Int.negSucc 1771, Int.ofNat 873,
    Int.negSucc 4, Int.ofNat 15, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 43890546890412554474, Int.ofNat 95765195233206360604, Int.negSucc 115656818922272588201, Int.ofNat 133516280818872872024, Int.negSucc 128595691557956179343, Int.ofNat 89021148000895642205, Int.negSucc 26571538424962934474, Int.negSucc 29376826947221393735,
    Int.ofNat 55401203943528468879, Int.negSucc 50545482955078235968, Int.ofNat 31002408089330907408, Int.negSucc 13214463685893920239, Int.ofNat 3640493890720885027, Int.negSucc 492498650517921672, Int.ofNat 17083273138983230, Int.negSucc 45806624541573748,
    Int.ofNat 26395891510590815, Int.ofNat 8294586459446504, Int.negSucc 11006103358120193, Int.negSucc 937194229270809, Int.ofNat 4785866602508215, Int.negSucc 578787209008172, Int.negSucc 2045034007912870, Int.ofNat 686999917422593,
    Int.ofNat 851517096292346, Int.negSucc 528009971127460, Int.negSucc 333151339556101, Int.ofNat 367741223422815, Int.ofNat 95814968504668, Int.negSucc 256895160162473, Int.ofNat 2332041592323, Int.ofNat 186603824669582,
    Int.negSucc 21919843647092, Int.negSucc 138862819852178, Int.ofNat 10027564661633, Int.ofNat 102821524165809, Int.ofNat 2580040150621, Int.negSucc 73073307496617, Int.negSucc 6148953437167, Int.ofNat 47910462618258,
    Int.ofNat 3465843846902, Int.negSucc 28171521497215, Int.ofNat 407844215003, Int.ofNat 14585467062588, Int.negSucc 2848991235188, Int.negSucc 6278957776932, Int.ofNat 3475215922893, Int.ofNat 1502776877549,
    Int.negSucc 2537733506545, Int.ofNat 758657931233, Int.ofNat 806035842765, Int.negSucc 883179525367, Int.ofNat 246744212607, Int.ofNat 148849382647, Int.negSucc 185523679509, Int.ofNat 104274276965,
    Int.negSucc 31455724361, Int.negSucc 6534146099, Int.ofNat 13011755972, Int.negSucc 8853727542, Int.ofNat 4782135571, Int.negSucc 1962975668, Int.ofNat 701242509, Int.negSucc 225915010,
    Int.ofNat 61519871, Int.negSucc 15181906, Int.ofNat 3698877, Int.negSucc 599389, Int.ofNat 159684, Int.negSucc 12968, Int.ofNat 4892, Int.negSucc 106,
    Int.ofNat 102, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 64902782744726702469, Int.negSucc 130968010871118718359, Int.ofNat 130916990377945344081, Int.negSucc 120129676724198996278, Int.ofNat 89021148000895642205, Int.negSucc 38510354217804400383, Int.negSucc 15242106441621321729, Int.ofNat 50690780603531074115,
    Int.negSucc 57486258509061961845, Int.ofNat 42845434722121768927, Int.negSucc 22576599679853692005, Int.ofNat 8098730947514181913, Int.negSucc 1636806350852570581, Int.ofNat 33653814669647593, Int.ofNat 10997429416969161, Int.ofNat 51681877566804819,
    Int.negSucc 18373197146752612, Int.negSucc 12832009560482164, Int.ofNat 9501302274187527, Int.ofNat 2762902698486528, Int.negSucc 4624412797438998, Int.negSucc 168039156114249, Int.ofNat 2142821807814760, Int.negSucc 397722335682321,
    Int.negSucc 950688937825451, Int.ofNat 420036881390262, Int.ofNat 398155835693421, Int.negSucc 321625598391710, Int.negSucc 146219647151080, Int.ofNat 240645081722750, Int.ofNat 37907651881784, Int.negSucc 191174497509052,
    Int.negSucc 4002735683906, Int.ofNat 148872643730523, Int.ofNat 2878409235177, Int.negSucc 105696357300020, Int.negSucc 6456987444075, Int.ofNat 68438134692465, Int.ofNat 4683489352693, Int.negSucc 41727245308061,
    Int.negSucc 7132693093, Int.ofNat 24390443542974, Int.negSucc 3493945447727, Int.negSucc 13443589360050, Int.ofNat 4728210243118, Int.ofNat 6497579182575, Int.negSucc 4372630845044, Int.negSucc 2018798941017,
    Int.ofNat 2928138890782, Int.negSucc 418294056534, Int.negSucc 975253530091, Int.ofNat 770457175019, Int.negSucc 196492879850, Int.negSucc 138742437206, Int.ofNat 191218541516, Int.negSucc 102851770716,
    Int.ofNat 22620634281, Int.ofNat 7301061361, Int.negSucc 12494169897, Int.ofNat 9047285526, Int.negSucc 4348166843, Int.ofNat 1832127327, Int.negSucc 653165790, Int.ofNat 196991381,
    Int.negSucc 55409739, Int.ofNat 13831369, Int.negSucc 2759841, Int.ofNat 688450, Int.negSucc 77895, Int.ofNat 24509, Int.negSucc 1036, Int.ofNat 604,
    Int.ofNat 1, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 52532590511923589933, Int.ofNat 101322319675666056318, Int.negSucc 88560983554973282998, Int.ofNat 63689876857123368898, Int.negSucc 26571538424962934474, Int.negSucc 15242106441621321729, Int.ofNat 47762740592816627607, Int.negSucc 59551221281107565247,
    Int.ofNat 50497862767647653136, Int.negSucc 31151228049962530501, Int.ofNat 13629056202027113901, Int.negSucc 3696375809075228682, Int.ofNat 280045085368995727, Int.ofNat 141272034201132074, Int.ofNat 23521867030825096, Int.negSucc 55596833396147673,
    Int.ofNat 6235301783313632, Int.ofNat 16492968642075957, Int.negSucc 6674183286184445, Int.negSucc 4654487669172526, Int.ofNat 4053131138858021, Int.ofNat 1032459125576055, Int.negSucc 2097234730541978, Int.ofNat 14497581413852,
    Int.ofNat 1021883599849134, Int.negSucc 258241016423685, Int.negSucc 475778739514173, Int.ofNat 266930948821982, Int.ofNat 196220447096536, Int.negSucc 225149074122324, Int.negSucc 69637888279643, Int.ofNat 179844084739631,
    Int.ofNat 31212522171591, Int.negSucc 137820222137165, Int.negSucc 27409053136975, Int.ofNat 101487896068773, Int.ofNat 26765386260689, Int.negSucc 71567837659215, Int.negSucc 20644398174079, Int.ofNat 47309100817516,
    Int.ofNat 11730554953282, Int.negSucc 28596742564854, Int.negSucc 4096207321070, Int.ofNat 15541531677803, Int.negSucc 582949355345, Int.negSucc 7290162342284, Int.ofNat 2549522648590, Int.ofNat 2279454509020,
    Int.negSucc 2371014247745, Int.ofNat 360352582164, Int.ofNat 924910965921, Int.negSucc 806830442010, Int.ofNat 159321172970, Int.ofNat 185425931833, Int.negSucc 182200469649, Int.ofNat 88947194489,
    Int.negSucc 21620650069, Int.negSucc 9614392079, Int.ofNat 13162292538, Int.negSucc 8163388300, Int.ofNat 4180872388, Int.negSucc 1660106729, Int.ofNat 569376707, Int.negSucc 178474054,
    Int.ofNat 47210495, Int.negSucc 11131914, Int.ofNat 2703202, Int.negSucc 399244, Int.ofNat 110865, Int.negSucc 7398, Int.ofNat 3184, Int.negSucc 33,
    Int.ofNat 61, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18316989558895560485, Int.negSucc 31942826057875337155, Int.ofNat 18019661922317281819, Int.ofNat 3849213535821700770, Int.negSucc 29376826947221393735, Int.ofNat 50690780603531074115, Int.negSucc 59551221281107565247, Int.ofNat 53035171039100524569,
    Int.negSucc 36186263585703185786, Int.ofNat 18266230345041409437, Int.negSucc 6103688335321310914, Int.ofNat 817452156609753818, Int.ofNat 282017570785609797, Int.negSucc 84741516871046543, Int.negSucc 73374942410436445, Int.ofNat 44767251467800233,
    Int.ofNat 8660478617581248, Int.negSucc 17388298408540309, Int.ofNat 2452150170438032, Int.ofNat 6150475674815728, Int.negSucc 2918328759014423, Int.negSucc 1925286547371392, Int.ofNat 1865195932134159, Int.ofNat 415960707028403,
    Int.negSucc 1018873587284836, Int.ofNat 60597919943068, Int.ofNat 519349366134729, Int.negSucc 172292445811552, Int.negSucc 251665366353432, Int.ofNat 185639908886299, Int.ofNat 118906283654175, Int.negSucc 171655063228168,
    Int.negSucc 63564793223306, Int.ofNat 138214175492602, Int.ofNat 45109253624460, Int.negSucc 96409310546134, Int.negSucc 35299609732073, Int.ofNat 60750061540881, Int.ofNat 23453532270072, Int.negSucc 36746483288467,
    Int.negSucc 11393009200449, Int.ofNat 22074331990629, Int.ofNat 2811522301223, Int.negSucc 12953367318321, Int.ofNat 1614797422197, Int.ofNat 6915242116433, Int.negSucc 3124419951396, Int.negSucc 2646952587358,
    Int.ofNat 2688251149925, Int.negSucc 14711377310, Int.negSucc 1115315492993, Int.ofNat 680387787613, Int.negSucc 82001759791, Int.negSucc 177405264672, Int.ofNat 180498681811, Int.negSucc 85333972217,
    Int.ofNat 12060464292, Int.ofNat 10962423740, Int.negSucc 12344066058, Int.ofNat 8133920765, Int.negSucc 3697838686, Int.ofNat 1476898244, Int.negSucc 509781983, Int.ofNat 147261266,
    Int.negSucc 39721413, Int.ofNat 9723003, Int.negSucc 1784144, Int.ofNat 456300, Int.negSucc 43320, Int.ofNat 15146, Int.negSucc 404, Int.ofNat 340,
    Int.ofNat 4, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 13072782173518321922, Int.negSucc 28977900692650817746, Int.ofNat 36711155022966349742, Int.negSucc 46901930505133540729, Int.ofNat 55401203943528468879, Int.negSucc 57486258509061961845, Int.ofNat 50497862767647653136, Int.negSucc 36186263585703185786,
    Int.ofNat 20075039660345927396, Int.negSucc 7753669521887738934, Int.ofNat 1414911470124954968, Int.ofNat 367255222083720861, Int.negSucc 246234557494804483, Int.negSucc 50093165212123594, Int.ofNat 88276251200248485, Int.negSucc 17313636916406082,
    Int.negSucc 20957751287585354, Int.ofNat 13936598105016985, Int.ofNat 2479784412898457, Int.negSucc 6633085169497116, Int.ofNat 1226614361092528, Int.ofNat 2626967355958916, Int.negSucc 1352292422323861, Int.negSucc 863262707104972,
    Int.ofNat 918236120282578, Int.ofNat 172461410533792, Int.negSucc 538479991832724, Int.ofNat 67038240399125, Int.ofNat 285703535770999, Int.negSucc 135700744810143, Int.negSucc 153006715106352, Int.ofNat 138640938347942,
    Int.ofNat 98996418141759, Int.negSucc 114768151593700, Int.negSucc 75713888497892, Int.ofNat 85406123397466, Int.ofNat 57324153055386, Int.negSucc 60452378361512, Int.negSucc 38604288011064, Int.ofNat 41054593374089,
    Int.ofNat 22024197627124, Int.negSucc 26171578649934, Int.negSucc 9934157205895, Int.ofNat 15346715999822, Int.ofNat 2577965782002, Int.negSucc 8027373933732, Int.ofNat 1094406063230, Int.ofNat 3145171481557,
    Int.negSucc 1987145737946, Int.negSucc 183014081109, Int.ofNat 1022224849010, Int.negSucc 665003066865, Int.ofNat 43849031316, Int.ofNat 220095801479, Int.negSucc 170265302108, Int.ofNat 67509603168,
    Int.negSucc 9583600574, Int.negSucc 12611439666, Int.ofNat 12820921489, Int.negSucc 7137564714, Int.ofNat 3404219760, Int.negSucc 1294264157, Int.ofNat 419256403, Int.negSucc 126245102,
    Int.ofNat 32167247, Int.negSucc 7046362, Int.ofNat 1720369, Int.negSucc 217367, Int.ofNat 65452, Int.negSucc 3044, Int.ofNat 1704, Int.ofNat 7,
    Int.ofNat 28, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26010553754511369627, Int.ofNat 52581899349562310023, Int.negSucc 53676457327613610112, Int.ofNat 53689343990654018469, Int.negSucc 50545482955078235968, Int.ofNat 42845434722121768927, Int.negSucc 31151228049962530501, Int.ofNat 18266230345041409437,
    Int.negSucc 7753669521887738934, Int.ofNat 1679449731511656168, Int.ofNat 393051459855856922, Int.negSucc 390654045295525782, Int.ofNat 3785312588380160, Int.ofNat 121111288479755283, Int.negSucc 54643783384312153, Int.negSucc 13490883192377814,
    Int.ofNat 24285596128292782, Int.negSucc 6358869843606750, Int.negSucc 6689931284901568, Int.ofNat 5622825126686916, Int.ofNat 785692251167989, Int.negSucc 2907727226768112, Int.ofNat 596021363747290, Int.ofNat 1205709765326295,
    Int.negSucc 673632214738581, Int.negSucc 405551235933828, Int.ofNat 486911467631754, Int.ofNat 71910080885847, Int.negSucc 309590790698937, Int.ofNat 64616391402892, Int.ofNat 192064065829665, Int.negSucc 106621996583494,
    Int.negSucc 126917065708716, Int.ofNat 95860161761777, Int.ofNat 92209083034146, Int.negSucc 66000615333956, Int.negSucc 67712610122957, Int.ofNat 40008776985972, Int.ofNat 44823421056514, Int.negSucc 24309870849864,
    Int.negSucc 24838243605254, Int.ofNat 15838555437845, Int.ofNat 10719768901176, Int.negSucc 10625530483363, Int.negSucc 2635037111176, Int.ofNat 6651498166429, Int.negSucc 1181368574824, Int.negSucc 3171472042877,
    Int.ofNat 2133553556147, Int.ofNat 476614432805, Int.negSucc 1192433730714, Int.ofNat 526917071112, Int.ofNat 54167296876, Int.negSucc 209724409340, Int.ofNat 157893319098, Int.negSucc 61962088357,
    Int.ofNat 614601029, Int.ofNat 14106918065, Int.negSucc 11589048823, Int.ofNat 6857079853, Int.negSucc 2918731945, Int.ofNat 1085427640, Int.negSucc 359069846, Int.ofNat 98107087,
    Int.negSucc 24821571, Int.ofNat 5975695, Int.negSucc 956387, Int.ofNat 258698, Int.negSucc 18106, Int.ofNat 7755, Int.negSucc 56, Int.ofNat 151,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22266459116955570496, Int.negSucc 43876049059968655461, Int.ofNat 41694655907879037752, Int.negSucc 37509007387527418297, Int.ofNat 31002408089330907408, Int.negSucc 22576599679853692005, Int.ofNat 13629056202027113901, Int.negSucc 6103688335321310914,
    Int.ofNat 1414911470124954968, Int.ofNat 393051459855856922, Int.negSucc 448181929001508787, Int.ofNat 48764737955785328, Int.ofNat 137589442836656316, Int.negSucc 90544077808602888, Int.ofNat 1746283696734351, Int.ofNat 30043990791156878,
    Int.negSucc 16945993778901631, Int.negSucc 2462210525497670, Int.ofNat 8470631898045291, Int.negSucc 3092000336622062, Int.negSucc 2612134197962234, Int.ofNat 2545679832778617, Int.ofNat 330477256260215, Int.negSucc 1360083672599444,
    Int.ofNat 314013244810031, Int.ofNat 590257136187113, Int.negSucc 373204920625913, Int.negSucc 198462512377771, Int.ofNat 283359135580050, Int.ofNat 19985245147008, Int.negSucc 204378231502268, Int.ofNat 46033513062605,
    Int.ofNat 155944525176367, Int.negSucc 55006474663828, Int.negSucc 118559388317351, Int.ofNat 44283402299925, Int.ofNat 83826501135369, Int.negSucc 33078749155695, Int.negSucc 53837651972183, Int.ofNat 24978824605988,
    Int.ofNat 31057593541859, Int.negSucc 18366161270473, Int.negSucc 15605032760440, Int.ofNat 12551524043748, Int.ofNat 6111903460368, Int.negSucc 7736640226461, Int.negSucc 827479412503, Int.ofNat 3779943804509,
    Int.negSucc 1303129523755, Int.negSucc 793909705226, Int.ofNat 1031279323905, Int.negSucc 445014650232, Int.negSucc 83646609531, Int.ofNat 237709654309, Int.negSucc 145638248611, Int.ofNat 41773085666,
    Int.ofNat 2641775458, Int.negSucc 14538331749, Int.ofNat 11695946594, Int.negSucc 5814974003, Int.ofNat 2538471928, Int.negSucc 916609093, Int.ofNat 275935678, Int.negSucc 78495348,
    Int.ofNat 19211270, Int.negSucc 3741952, Int.ofNat 940779, Int.negSucc 91329, Int.ofNat 32239, Int.negSucc 690, Int.ofNat 726, Int.ofNat 14,
    Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12496171442956912287, Int.ofNat 24199276089241277612, Int.negSucc 21841248965407424292, Int.ofNat 18048517928826917324, Int.negSucc 13214463685893920239, Int.ofNat 8098730947514181913, Int.negSucc 3696375809075228682, Int.ofNat 817452156609753818,
    Int.ofNat 367255222083720861, Int.negSucc 390654045295525782, Int.ofNat 48764737955785328, Int.ofNat 141865383648260674, Int.negSucc 112305367215276686, Int.ofNat 16616550679815310, Int.ofNat 31490551329801966, Int.negSucc 25952401509468469,
    Int.ofNat 3969220305383689, Int.ofNat 8592086436950262, Int.negSucc 7039814513304008, Int.negSucc 210209660685465, Int.ofNat 3604532335868329, Int.negSucc 1506483677138374, Int.negSucc 1179325684151828, Int.ofNat 1198551499478389,
    Int.ofNat 139009788922484, Int.negSucc 680438502108206, Int.ofNat 183557756645260, Int.ofNat 315081953554722, Int.negSucc 231573734440087, Int.negSucc 103568907591010, Int.ofNat 200746821801530, Int.ofNat 9611150732194,
    Int.negSucc 158492061873227, Int.ofNat 12677157672771, Int.ofNat 121411988023486, Int.negSucc 8176075490322, Int.negSucc 89202096638407, Int.ofNat 2802249119066, Int.ofNat 60101729941168, Int.negSucc 2541859179597,
    Int.negSucc 35674490074370, Int.ofNat 4457427071430, Int.ofNat 18081122547420, Int.negSucc 5575080199454, Int.negSucc 7245983536223, Int.ofNat 5109413083568, Int.ofNat 1322236649299, Int.negSucc 3272674194208,
    Int.ofNat 1180667408285, Int.ofNat 953024401715, Int.negSucc 1122654719715, Int.ofNat 308304142987, Int.ofNat 185460432365, Int.negSucc 221420945016, Int.ofNat 121608769349, Int.negSucc 35002083981,
    Int.negSucc 9441009222, Int.ofNat 15695369142, Int.negSucc 10085021626, Int.ofNat 5304965503, Int.negSucc 2102337793, Int.ofNat 714520058, Int.negSucc 223890210, Int.ofNat 57357181,
    Int.negSucc 13141353, Int.ofNat 3164850, Int.negSucc 403262, Int.ofNat 123095, Int.negSucc 4777, Int.ofNat 3187, Int.ofNat 44, Int.ofNat 50,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4844389781934276083, Int.negSucc 9214015934398252340, Int.ofNat 7865486025600056168, Int.negSucc 5877461362644570103, Int.ofNat 3640493890720885027, Int.negSucc 1636806350852570581, Int.ofNat 280045085368995727, Int.ofNat 282017570785609797,
    Int.negSucc 246234557494804483, Int.ofNat 3785312588380160, Int.ofNat 137589442836656316, Int.negSucc 112305367215276686, Int.ofNat 22778012615581398, Int.ofNat 31129391729540587, Int.negSucc 31700750166274332, Int.ofNat 9861681373250142,
    Int.ofNat 6803341684261246, Int.negSucc 9585703643472063, Int.ofNat 3091450949490124, Int.ofNat 3070516260267185, Int.negSucc 3325084907011334, Int.ofNat 39849441339486, Int.ofNat 1682994844568597, Int.negSucc 729575402868251,
    Int.negSucc 547190505917158, Int.ofNat 609858241985134, Int.ofNat 47976810616094, Int.negSucc 367590156894024, Int.ofNat 118889154415654, Int.ofNat 183968904411070, Int.negSucc 162878876783760, Int.negSucc 81438348886501,
    Int.ofNat 156998465062191, Int.ofNat 38294875301742, Int.negSucc 125306022575999, Int.negSucc 21909595736669, Int.ofNat 87180989210460, Int.ofNat 11308874962557, Int.negSucc 55384630690218, Int.negSucc 2034981039419,
    Int.ofNat 32982397260891, Int.negSucc 3943923737798, Int.negSucc 18232594188529, Int.ofNat 6072496906072, Int.ofNat 8783026781124, Int.negSucc 5642186403333, Int.negSucc 2831891587623, Int.ofNat 3746810577889,
    Int.negSucc 334740262190, Int.negSucc 1310982019675, Int.ofNat 889440866985, Int.negSucc 162872166449, Int.negSucc 195703839685, Int.ofNat 224457422362, Int.negSucc 107664036178, Int.ofNat 15563129951,
    Int.ofNat 12600203750, Int.negSucc 14662614844, Int.ofNat 9725352800, Int.negSucc 4326677018, Int.ofNat 1696890263, Int.negSucc 577872644, Int.ofNat 159342264, Int.negSucc 41697929,
    Int.ofNat 9896963, Int.negSucc 1586275, Int.ofNat 433820, Int.negSucc 25906, Int.ofNat 12842, Int.ofNat 78, Int.ofNat 233, Int.ofNat 7,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1251194507317250721, Int.ofNat 2319753630019325633, Int.negSucc 1821921534885330870, Int.ofNat 1148549389310232762, Int.negSucc 492498650517921672, Int.ofNat 33653814669647593, Int.ofNat 141272034201132074, Int.negSucc 84741516871046543,
    Int.negSucc 50093165212123594, Int.ofNat 121111288479755283, Int.negSucc 90544077808602888, Int.ofNat 16616550679815310, Int.ofNat 31129391729540587, Int.negSucc 33671538041897672, Int.ofNat 13261085310124441, Int.ofNat 4850871970959994,
    Int.negSucc 10616318457157964, Int.ofNat 5971928271229470, Int.ofNat 1397665422522157, Int.negSucc 4262758622686386, Int.ofNat 1786132244511710, Int.ofNat 1355276180907300, Int.negSucc 1599011962810594, Int.ofNat 34976534007560,
    Int.ofNat 808726611349177, Int.negSucc 394758190172245, Int.negSucc 267572273606659, Int.ofNat 346598550798971, Int.ofNat 4808720404953, Int.negSucc 220162575673527, Int.ofNat 94583920482501, Int.ofNat 133434637898369,
    Int.negSucc 113592102802635, Int.negSucc 89979019650206, Int.ofNat 100163351186399, Int.ofNat 64676614265035, Int.negSucc 78129273071998, Int.negSucc 43435249227099, Int.ofNat 55887880677386, Int.ofNat 24647995574590,
    Int.negSucc 36247172883883, Int.negSucc 10532326523521, Int.ofNat 20942957017097, Int.ofNat 1964162861844, Int.negSucc 10440897166061, Int.ofNat 2012101518569, Int.ofNat 3771540209619, Int.negSucc 2635103643033,
    Int.negSucc 83780741105, Int.ofNat 1252823861921, Int.negSucc 847108354940, Int.ofNat 52975976712, Int.ofNat 274844183629, Int.negSucc 201487404599, Int.ofNat 75187815480, Int.negSucc 8762613451,
    Int.negSucc 15917954536, Int.ofNat 15090137363, Int.negSucc 7946551731, Int.ofNat 3672057868, Int.negSucc 1352576918, Int.ofNat 412051599, Int.negSucc 120114459, Int.ofNat 28891410,
    Int.negSucc 5620417, Int.ofNat 1417808, Int.negSucc 119559, Int.ofNat 47696, Int.negSucc 191, Int.ofNat 995, Int.ofNat 32, Int.ofNat 11,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 206390570712455453, Int.negSucc 367938697659034903, Int.ofNat 252658460990952508, Int.negSucc 116628863719130245, Int.ofNat 17083273138983230, Int.ofNat 10997429416969161, Int.ofNat 23521867030825096, Int.negSucc 73374942410436445,
    Int.ofNat 88276251200248485, Int.negSucc 54643783384312153, Int.ofNat 1746283696734351, Int.ofNat 31490551329801966, Int.negSucc 31700750166274332, Int.ofNat 13261085310124441, Int.ofNat 4070059131379215, Int.negSucc 10832068558394609,
    Int.ofNat 7714199928230196, Int.negSucc 398539500187263, Int.negSucc 4300267362782439, Int.ofNat 3336309348996879, Int.ofNat 326637715324562, Int.negSucc 2055716020336225, Int.ofNat 902817780491478, Int.ofNat 631320312961185,
    Int.negSucc 779963481514553, Int.ofNat 50182821808099, Int.ofNat 418655181101703, Int.negSucc 236443752369914, Int.negSucc 144249940018005, Int.ofNat 224212959618247, Int.negSucc 9653417569271, Int.negSucc 168737971554462,
    Int.ofNat 66236666683082, Int.ofNat 122501569297423, Int.negSucc 66172986078995, Int.negSucc 88132570461217, Int.ofNat 48140594060522, Int.ofNat 58395983036665, Int.negSucc 32092994310692, Int.negSucc 32746665559842,
    Int.ofNat 21548792579005, Int.ofNat 14189532084463, Int.negSucc 14364633188296, Int.negSucc 3415645056278, Int.ofNat 8797190475156, Int.negSucc 1536371161470, Int.negSucc 4145232176772, Int.ofNat 2680445208540,
    Int.ofNat 718240103735, Int.negSucc 1513497509060, Int.ofNat 577480416831, Int.ofNat 123115735538, Int.negSucc 259319685013, Int.ofNat 175485105646, Int.negSucc 61267327198, Int.negSucc 5970961143,
    Int.ofNat 18137449475, Int.negSucc 12844575608, Int.ofNat 7166128086, Int.negSucc 2873767313, Int.ofNat 990555572, Int.negSucc 315216710, Int.ofNat 79002224, Int.negSucc 18072174,
    Int.ofNat 4316388, Int.negSucc 486103, Int.ofNat 163949, Int.negSucc 2745, Int.ofNat 3914, Int.ofNat 120, Int.ofNat 50, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42313607721282433, Int.ofNat 78036103943908061, Int.negSucc 62752697305998262, Int.ofNat 49198512667709463, Int.negSucc 45806624541573748, Int.ofNat 51681877566804819, Int.negSucc 55596833396147673, Int.ofNat 44767251467800233,
    Int.negSucc 17313636916406082, Int.negSucc 13490883192377814, Int.ofNat 30043990791156878, Int.negSucc 25952401509468469, Int.ofNat 9861681373250142, Int.ofNat 4850871970959994, Int.negSucc 10832068558394609, Int.ofNat 8252070048020909,
    Int.negSucc 1486980531226536, Int.negSucc 3922338909604464, Int.ofNat 4302547860776491, Int.negSucc 853460144081227, Int.negSucc 1988285514021463, Int.ofNat 1739396224351911, Int.ofNat 110920249287757, Int.negSucc 989325103735241,
    Int.ofNat 469729741509877, Int.ofNat 276468260892858, Int.negSucc 421909659702513, Int.ofNat 54721821329493, Int.ofNat 235137076399034, Int.negSucc 155184944146552, Int.negSucc 88793180731429, Int.ofNat 167707579173625,
    Int.ofNat 13825196320064, Int.negSucc 146152811731087, Int.ofNat 13431646579900, Int.ofNat 110402046320842, Int.negSucc 21145946711710, Int.negSucc 73793904286478, Int.ofNat 22309010141830, Int.ofNat 43904021637558,
    Int.negSucc 19819503708376, Int.negSucc 22795447517234, Int.ofNat 15074564636850, Int.ofNat 9505221729015, Int.negSucc 9842946381350, Int.negSucc 2014429973142, Int.ofNat 5054919104839, Int.negSucc 1186409772243,
    Int.negSucc 1307014033739, Int.ofNat 1212606808520, Int.negSucc 388856646453, Int.negSucc 176733855166, Int.ofNat 288943629428, Int.negSucc 149171687440, Int.ofNat 28143650016, Int.ofNat 11449511520,
    Int.negSucc 17636358152, Int.ofNat 12395426846, Int.negSucc 5539804901, Int.ofNat 2206667780, Int.negSucc 755581778, Int.ofNat 202842634, Int.negSucc 53017306, Int.ofNat 12294557,
    Int.negSucc 1773464, Int.ofNat 523437, Int.negSucc 17028, Int.ofNat 14256, Int.ofNat 398, Int.ofNat 211, Int.ofNat 8, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 20576550130081171, Int.negSucc 39820925610535841, Int.ofNat 36376526419463024, Int.negSucc 31898499897007675, Int.ofNat 26395891510590815, Int.negSucc 18373197146752612, Int.ofNat 6235301783313632, Int.ofNat 8660478617581248,
    Int.negSucc 20957751287585354, Int.ofNat 24285596128292782, Int.negSucc 16945993778901631, Int.ofNat 3969220305383689, Int.ofNat 6803341684261246, Int.negSucc 10616318457157964, Int.ofNat 7714199928230196, Int.negSucc 1486980531226536,
    Int.negSucc 3699308469543592, Int.ofNat 4709867904521290, Int.negSucc 1742868391513074, Int.negSucc 1630138052159400, Int.ofNat 2271279991649416, Int.negSucc 556283332258210, Int.negSucc 957674034113398, Int.ofNat 865326503540828,
    Int.ofNat 11157371378009, Int.negSucc 484800818919334, Int.ofNat 290724542892069, Int.ofNat 128582212130945, Int.negSucc 256699992951601, Int.ofNat 56662826619731, Int.ofNat 151792844090817, Int.negSucc 119083918142449,
    Int.negSucc 80885391553502, Int.ofNat 122322683051894, Int.ofNat 47012980708621, Int.negSucc 102951539014765, Int.negSucc 28607718692527, Int.ofNat 76012857436750, Int.ofNat 14366713290901, Int.negSucc 48949940117614,
    Int.negSucc 3463508354042, Int.ofNat 26955654649790, Int.negSucc 2828679886064, Int.negSucc 12107800062627, Int.ofNat 4870036485784, Int.ofNat 3429584000593, Int.negSucc 3875225589523, Int.ofNat 650041015376,
    Int.ofNat 1467932785224, Int.negSucc 1232428921115, Int.ofNat 160678217724, Int.ofNat 322468757856, Int.negSucc 251369059708, Int.ofNat 101673790718, Int.negSucc 16650327487, Int.negSucc 18456417916,
    Int.ofNat 18390819651, Int.negSucc 9661272121, Int.ofNat 4531104189, Int.negSucc 1657439400, Int.ofNat 489599285, Int.negSucc 142454954, Int.ofNat 32901883, Int.negSucc 5871259,
    Int.ofNat 1557532, Int.negSucc 80772, Int.ofNat 48226, Int.ofNat 1156, Int.ofNat 815, Int.ofNat 35, Int.ofNat 5, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1194364421963735, Int.ofNat 1610922492718968, Int.ofNat 626708402227063, Int.negSucc 4031540179608985, Int.ofNat 8294586459446504, Int.negSucc 12832009560482164, Int.ofNat 16492968642075957, Int.negSucc 17388298408540309,
    Int.ofNat 13936598105016985, Int.negSucc 6358869843606750, Int.negSucc 2462210525497670, Int.ofNat 8592086436950262, Int.negSucc 9585703643472063, Int.ofNat 5971928271229470, Int.negSucc 398539500187263, Int.negSucc 3922338909604464,
    Int.ofNat 4709867904521290, Int.negSucc 2080983542046330, Int.negSucc 1333012989606345, Int.ofNat 2526875336476659, Int.negSucc 1129201738100511, Int.negSucc 720759223848328, Int.ofNat 1144818311687058, Int.negSucc 315355430349914,
    Int.negSucc 430355140130231, Int.ofNat 455391250661857, Int.negSucc 44443179056186, Int.negSucc 269677903614904, Int.ofNat 194040284678340, Int.ofNat 70190414221678, Int.negSucc 182524777937926, Int.ofNat 47615586583009,
    Int.ofNat 134528496917236, Int.negSucc 84141479725209, Int.negSucc 92579752039704, Int.ofNat 75832583737460, Int.ofNat 58393785044518, Int.negSucc 55210366131482, Int.negSucc 30306904617901, Int.ofNat 36589058911428,
    Int.ofNat 10542734198585, Int.negSucc 22547709578511, Int.ofNat 193248555929, Int.ofNat 12369860379006, Int.negSucc 4192988540179, Int.negSucc 5123856488807, Int.ofNat 4088121544764, Int.ofNat 632537759584,
    Int.negSucc 1934504012570, Int.ofNat 785748174235, Int.ofNat 108710610818, Int.negSucc 306003589263, Int.ofNat 221006716462, Int.negSucc 78313202242, Int.negSucc 7450485875, Int.ofNat 21643299778,
    Int.negSucc 15123459353, Int.ofNat 8504980401, Int.negSucc 3331851047, Int.ofNat 1110666450, Int.negSucc 351585925, Int.ofNat 83053151, Int.negSucc 17769901, Int.ofNat 4334087,
    Int.negSucc 325842, Int.ofNat 151916, Int.ofNat 2832, Int.ofNat 2934, Int.ofNat 134, Int.ofNat 23, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5684728937821977, Int.ofNat 11441507574091243, Int.negSucc 11584406295324589, Int.ofNat 11552809093902485, Int.negSucc 11006103358120193, Int.ofNat 9501302274187527, Int.negSucc 6674183286184445, Int.ofNat 2452150170438032,
    Int.ofNat 2479784412898457, Int.negSucc 6689931284901568, Int.ofNat 8470631898045291, Int.negSucc 7039814513304008, Int.ofNat 3091450949490124, Int.ofNat 1397665422522157, Int.negSucc 4300267362782439, Int.ofNat 4302547860776491,
    Int.negSucc 1742868391513074, Int.negSucc 1333012989606345, Int.ofNat 2608998327091971, Int.negSucc 1447780616601548, Int.negSucc 489209384626823, Int.ofNat 1284590041379346, Int.negSucc 644407466410078, Int.negSucc 298932134758907,
    Int.ofNat 557102937094680, Int.negSucc 222380685388984, Int.negSucc 183359134904274, Int.ofNat 278738467074907, Int.negSucc 50351371407961, Int.negSucc 164082210086356, Int.ofNat 139000441762237, Int.ofNat 54784006778123,
    Int.negSucc 150881333029743, Int.ofNat 5327524498318, Int.ofNat 127000012439956, Int.negSucc 29621535288142, Int.negSucc 90489111686194, Int.ofNat 35258486510773, Int.ofNat 55434877125887, Int.negSucc 31143687300171,
    Int.negSucc 28596634962266, Int.ofNat 22664404505274, Int.ofNat 11304622239597, Int.negSucc 13841893798298, Int.negSucc 1888899576779, Int.ofNat 6558003366016, Int.negSucc 1747862497725, Int.negSucc 1528355462808,
    Int.ofNat 1522194807079, Int.negSucc 523558541573, Int.negSucc 210517381864, Int.ofNat 359900793071, Int.negSucc 176931817797, Int.ofNat 28395065440, Int.ofNat 14817460185, Int.negSucc 20828064264,
    Int.ofNat 14402401269, Int.negSucc 6144476661, Int.ofNat 2363805273, Int.negSucc 798718942, Int.ofNat 198442184, Int.negSucc 49424259, Int.ofNat 11317624, Int.negSucc 1164133,
    Int.ofNat 446643, Int.ofNat 5189, Int.ofNat 9852, Int.ofNat 471, Int.ofNat 88, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1230591824613231, Int.negSucc 2258149061532439, Int.ofNat 1628422080528244, Int.negSucc 561722556382610, Int.negSucc 937194229270809, Int.ofNat 2762902698486528, Int.negSucc 4654487669172526, Int.ofNat 6150475674815728,
    Int.negSucc 6633085169497116, Int.ofNat 5622825126686916, Int.negSucc 3092000336622062, Int.negSucc 210209660685465, Int.ofNat 3070516260267185, Int.negSucc 4262758622686386, Int.ofNat 3336309348996879, Int.negSucc 853460144081227,
    Int.negSucc 1630138052159400, Int.ofNat 2526875336476659, Int.negSucc 1447780616601548, Int.negSucc 408268811467462, Int.ofNat 1329931854082294, Int.negSucc 853786151091118, Int.negSucc 150790741516967, Int.ofNat 624957059349462,
    Int.negSucc 372941553102789, Int.negSucc 77741441177390, Int.ofNat 302485464957276, Int.negSucc 181006061284028, Int.negSucc 90630150639614, Int.ofNat 187719125844561, Int.negSucc 51205047819238, Int.negSucc 120702863296205,
    Int.ofNat 106709225634845, Int.ofNat 67430163258262, Int.negSucc 111082195456066, Int.negSucc 36018965813131, Int.ofNat 90833795943976, Int.ofNat 15779682479800, Int.negSucc 61760565896770, Int.negSucc 2194715898488,
    Int.ofNat 34756375511036, Int.negSucc 5030084465498, Int.negSucc 15452307859887, Int.ofNat 6846990781453, Int.ofNat 4152423936131, Int.negSucc 5067441657185, Int.ofNat 923894176963, Int.ofNat 1884900131638,
    Int.negSucc 1557705167106, Int.ofNat 149241655847, Int.ofNat 426755971290, Int.negSucc 294149860769, Int.ofNat 106254733821, Int.negSucc 13190805945, Int.negSucc 23858195776, Int.ofNat 21507462315,
    Int.negSucc 10403734767, Int.ofNat 4703318507, Int.negSucc 1672822789, Int.ofNat 450047202, Int.negSucc 126797520, Int.ofNat 27836068, Int.negSucc 3758896, Int.ofNat 1228092,
    Int.ofNat 3028, Int.ofNat 30958, Int.ofNat 1545, Int.ofNat 311, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2166043715122669, Int.negSucc 4380962231174887, Int.ofNat 4531645503598787, Int.negSucc 4696094201491525, Int.ofNat 4785866602508215, Int.negSucc 4624412797438998, Int.ofNat 4053131138858021, Int.negSucc 2918328759014423,
    Int.ofNat 1226614361092528, Int.ofNat 785692251167989, Int.negSucc 2612134197962234, Int.ofNat 3604532335868329, Int.negSucc 3325084907011334, Int.ofNat 1786132244511710, Int.ofNat 326637715324562, Int.negSucc 1988285514021463,
    Int.ofNat 2271279991649416, Int.negSucc 1129201738100511, Int.negSucc 489209384626823, Int.ofNat 1329931854082294, Int.negSucc 912450857269297, Int.negSucc 55111354639033, Int.ofNat 632688942606786, Int.negSucc 482448022590673,
    Int.ofNat 799957510922, Int.ofNat 290943848336665, Int.negSucc 258821741905279, Int.ofNat 2101552395613, Int.ofNat 199855005572153, Int.negSucc 138251970307489, Int.negSucc 56333484693581, Int.ofNat 151570174379014,
    Int.negSucc 39177348513027, Int.negSucc 120067536129782, Int.ofNat 69190205017706, Int.ofNat 79990002900451, Int.negSucc 63150936198258, Int.negSucc 43100780380420, Int.ofNat 46447677936742, Int.ofNat 15877386719016,
    Int.negSucc 29943435031596, Int.negSucc 603034130031, Int.ofNat 16677584851313, Int.negSucc 5179337888429, Int.negSucc 7033768129827, Int.ofNat 5194846356589, Int.ofNat 1123756936788, Int.negSucc 2531555197645,
    Int.ofNat 835163327079, Int.ofNat 245926389642, Int.negSucc 379006158179, Int.ofNat 240498371269, Int.negSucc 74273701611, Int.negSucc 18249192339, Int.ofNat 27026110129, Int.negSucc 16180159552,
    Int.ofNat 8700995334, Int.negSucc 3234172668, Int.ofNat 970492259, Int.negSucc 300846397, Int.ofNat 64741991, Int.negSucc 11100753, Int.ofNat 3163567, Int.negSucc 29584,
    Int.ofNat 91243, Int.ofNat 4755, Int.ofNat 1029, Int.ofNat 36, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 905762844132567, Int.ofNat 1733012405536523, Int.negSucc 1522897622638141, Int.ofNat 1133084769680242, Int.negSucc 578787209008172, Int.negSucc 168039156114249, Int.ofNat 1032459125576055, Int.negSucc 1925286547371392,
    Int.ofNat 2626967355958916, Int.negSucc 2907727226768112, Int.ofNat 2545679832778617, Int.negSucc 1506483677138374, Int.ofNat 39849441339486, Int.ofNat 1355276180907300, Int.negSucc 2055716020336225, Int.ofNat 1739396224351911,
    Int.negSucc 556283332258210, Int.negSucc 720759223848328, Int.ofNat 1284590041379346, Int.negSucc 853786151091118, Int.negSucc 55111354639033, Int.ofNat 617775563076580, Int.negSucc 539278621473003, Int.ofNat 75488376657406,
    Int.ofNat 271551672669993, Int.negSucc 285438800710352, Int.ofNat 80299083464160, Int.ofNat 158754492402958, Int.negSucc 190882666856116, Int.ofNat 11037408419916, Int.ofNat 142009715305097, Int.negSucc 109634388341010,
    Int.negSucc 63064343433151, Int.ofNat 133107468428404, Int.ofNat 6598709855835, Int.negSucc 111642475079397, Int.ofNat 22450027454602, Int.ofNat 75022176606828, Int.negSucc 30719425318119, Int.negSucc 41369645625842,
    Int.ofNat 26516165086512, Int.ofNat 17711876452994, Int.negSucc 17631500125791, Int.negSucc 4181545488845, Int.ofNat 8867962229321, Int.negSucc 1441874960911, Int.negSucc 2435410846616, Int.ofNat 1762094340272,
    Int.negSucc 400421172403, Int.negSucc 346337725890, Int.ofNat 424584763941, Int.negSucc 174646936625, Int.ofNat 6736440125, Int.ofNat 25035538107, Int.negSucc 23091887337, Int.ofNat 14843784207,
    Int.negSucc 5780168023, Int.ofNat 1990861288, Int.negSucc 661330972, Int.ofNat 143013213, Int.negSucc 30215639, Int.ofNat 7646420, Int.negSucc 187551, Int.ofNat 252752,
    Int.ofNat 13760, Int.ofNat 3200, Int.ofNat 115, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 819119902200042, Int.ofNat 1680227146991960, Int.negSucc 1767594672892160, Int.ofNat 1912678693918257, Int.negSucc 2045034007912870, Int.ofNat 2142821807814760, Int.negSucc 2097234730541978, Int.ofNat 1865195932134159,
    Int.negSucc 1352292422323861, Int.ofNat 596021363747290, Int.ofNat 330477256260215, Int.negSucc 1179325684151828, Int.ofNat 1682994844568597, Int.negSucc 1599011962810594, Int.ofNat 902817780491478, Int.ofNat 110920249287757,
    Int.negSucc 957674034113398, Int.ofNat 1144818311687058, Int.negSucc 644407466410078, Int.negSucc 150790741516967, Int.ofNat 632688942606786, Int.negSucc 539278621473003, Int.ofNat 115051173752120, Int.ofNat 257875289452932,
    Int.negSucc 315011322685866, Int.ofNat 130291673403765, Int.ofNat 99949764070855, Int.negSucc 208817586742379, Int.ofNat 89067192584871, Int.ofNat 102808030567872, Int.negSucc 140803742426230, Int.ofNat 12649037814393,
    Int.ofNat 120121994991900, Int.negSucc 75736502218608, Int.negSucc 81978877737112, Int.ofNat 89500793459711, Int.ofNat 45736777285373, Int.negSucc 73278037359533, Int.negSucc 17874118560259, Int.ofNat 46696550783049,
    Int.ofNat 1074364059792, Int.negSucc 23215252897309, Int.ofNat 5730873880393, Int.ofNat 7762260005928, Int.negSucc 5726198105132, Int.negSucc 80061078848, Int.ofNat 2586438574285, Int.negSucc 1622304492145,
    Int.negSucc 87275701867, Int.ofNat 599500362361, Int.negSucc 306896026687, Int.ofNat 68443179110, Int.ofNat 6367297799, Int.negSucc 30067963598, Int.ofNat 23062650279, Int.negSucc 9570230359,
    Int.ofNat 3881149240, Int.negSucc 1348285334, Int.ofNat 301443818, Int.negSucc 76212126, Int.ofNat 17363614, Int.negSucc 763215, Int.ofNat 659259, Int.ofNat 37519,
    Int.ofNat 9359, Int.ofNat 347, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 566777214250395, Int.negSucc 1112794701289153, Int.ofNat 1034069393551120, Int.negSucc 901470353804967, Int.ofNat 686999917422593, Int.negSucc 397722335682321, Int.ofNat 14497581413852, Int.ofNat 415960707028403,
    Int.negSucc 863262707104972, Int.ofNat 1205709765326295, Int.negSucc 1360083672599444, Int.ofNat 1198551499478389, Int.negSucc 729575402868251, Int.ofNat 34976534007560, Int.ofNat 631320312961185, Int.negSucc 989325103735241,
    Int.ofNat 865326503540828, Int.negSucc 315355430349914, Int.negSucc 298932134758907, Int.ofNat 624957059349462, Int.negSucc 482448022590673, Int.ofNat 75488376657406, Int.ofNat 257875289452932, Int.negSucc 335875750370233,
    Int.ofNat 154600024624923, Int.ofNat 79726955635563, Int.negSucc 206639521274885, Int.ofNat 149887211932897, Int.ofNat 53966032459081, Int.negSucc 163347438829884, Int.ofNat 75893120619213, Int.ofNat 75538715633147,
    Int.negSucc 123829402205840, Int.negSucc 1626446724270, Int.ofNat 113516960000631, Int.negSucc 31364063350977, Int.negSucc 77025924712713, Int.ofNat 37199481779695, Int.ofNat 38739546764428, Int.negSucc 30680757994017,
    Int.negSucc 11935326937684, Int.ofNat 20210491478682, Int.negSucc 1405183843143, Int.negSucc 10043303248881, Int.ofNat 4946801686933, Int.ofNat 2622080749025, Int.negSucc 3173005522541, Int.ofNat 510568508881,
    Int.ofNat 617906052578, Int.negSucc 444942769687, Int.ofNat 190919603310, Int.negSucc 39513737826, Int.negSucc 34941351020, Int.ofNat 31965684420, Int.negSucc 14740958980, Int.ofNat 7171183792,
    Int.negSucc 2550118191, Int.ofNat 609220599, Int.negSucc 178820445, Int.ofNat 37085002, Int.negSucc 2551038, Int.ofNat 1621899, Int.ofNat 96579, Int.ofNat 25802,
    Int.ofNat 982, Int.ofNat 36, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 293966431056900, Int.negSucc 607928656850469, Int.ofNat 662635323175973, Int.negSucc 748187289733776, Int.ofNat 851517096292346, Int.negSucc 950688937825451, Int.ofNat 1021883599849134, Int.negSucc 1018873587284836,
    Int.ofNat 918236120282578, Int.negSucc 673632214738581, Int.ofNat 314013244810031, Int.ofNat 139009788922484, Int.negSucc 547190505917158, Int.ofNat 808726611349177, Int.negSucc 779963481514553, Int.ofNat 469729741509877,
    Int.ofNat 11157371378009, Int.negSucc 430355140130231, Int.ofNat 557102937094680, Int.negSucc 372941553102789, Int.ofNat 799957510922, Int.ofNat 271551672669993, Int.negSucc 315011322685866, Int.ofNat 154600024624923,
    Int.ofNat 83274603903021, Int.negSucc 202048708824058, Int.ofNat 162014606180035, Int.ofNat 13179736808777, Int.negSucc 168232699113127, Int.ofNat 120198479798321, Int.ofNat 42342309328761, Int.negSucc 135532188797742,
    Int.ofNat 64659534547506, Int.ofNat 89686719925296, Int.negSucc 102095500749296, Int.negSucc 35713102209057, Int.ofNat 89541264452191, Int.negSucc 1315717252120, Int.negSucc 58959526844348, Int.ofNat 16811368856161,
    Int.ofNat 30336832506595, Int.negSucc 17308099454029, Int.negSucc 10836680375177, Int.ofNat 11159833661550, Int.ofNat 894343530137, Int.negSucc 4230184763691, Int.ofNat 1530682454213, Int.ofNat 232822448870,
    Int.negSucc 545124856181, Int.ofNat 399078151480, Int.negSucc 120398672031, Int.negSucc 33415682647, Int.ofNat 37983196100, Int.negSucc 21301755731, Int.ofNat 12502029641, Int.negSucc 4472242393,
    Int.ofNat 1186057214, Int.negSucc 391445892, Int.ofNat 74562461, Int.negSucc 7496934, Int.ofNat 3769425, Int.ofNat 235067, Int.ofNat 67159, Int.ofNat 2619,
    Int.ofNat 100, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 340264117869207, Int.ofNat 680064364202965, Int.negSucc 649034201048564, Int.ofNat 609583831126013, Int.negSucc 528009971127460, Int.ofNat 420036881390262, Int.negSucc 258241016423685, Int.ofNat 60597919943068,
    Int.ofNat 172461410533792, Int.negSucc 405551235933828, Int.ofNat 590257136187113, Int.negSucc 680438502108206, Int.ofNat 609858241985134, Int.negSucc 394758190172245, Int.ofNat 50182821808099, Int.ofNat 276468260892858,
    Int.negSucc 484800818919334, Int.ofNat 455391250661857, Int.negSucc 222380685388984, Int.negSucc 77741441177390, Int.ofNat 290943848336665, Int.negSucc 285438800710352, Int.ofNat 130291673403765, Int.ofNat 79726955635563,
    Int.negSucc 202048708824058, Int.ofNat 155317357821496, Int.negSucc 7967109921498, Int.negSucc 143665948327692, Int.ofNat 145696383592976, Int.ofNat 10921533673747, Int.negSucc 128691414257638, Int.ofNat 92816567415401,
    Int.ofNat 45084779336438, Int.negSucc 122902836031036, Int.ofNat 24999438494028, Int.ofNat 100044004215757, Int.negSucc 54094334741422, Int.negSucc 59125355818061, Int.ofNat 50188232727554, Int.ofNat 24270847760409,
    Int.negSucc 32407007923799, Int.negSucc 3891077037477, Int.ofNat 14862206508617, Int.negSucc 3495755022659, Int.negSucc 3447753817743, Int.ofNat 2961461508533, Int.negSucc 844480020335, Int.negSucc 549418202809,
    Int.ofNat 701033903883, Int.negSucc 236913618267, Int.negSucc 16677437070, Int.ofNat 35018906000, Int.negSucc 29350307828, Int.ofNat 20427043004, Int.negSucc 7261175274, Int.ofNat 2233304914,
    Int.negSucc 801205405, Int.ofNat 141222808, Int.negSucc 19945014, Int.ofNat 8287834, Int.ofNat 541762, Int.ofNat 165270, Int.ofNat 6600, Int.ofNat 256,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88350200594983, Int.ofNat 179422210395783, Int.negSucc 218371340285923, Int.ofNat 260347959608763, Int.negSucc 333151339556101, Int.ofNat 398155835693421, Int.negSucc 475778739514173, Int.ofNat 519349366134729,
    Int.negSucc 538479991832724, Int.ofNat 486911467631754, Int.negSucc 373204920625913, Int.ofNat 183557756645260, Int.ofNat 47976810616094, Int.negSucc 267572273606659, Int.ofNat 418655181101703, Int.negSucc 421909659702513,
    Int.ofNat 290724542892069, Int.negSucc 44443179056186, Int.negSucc 183359134904274, Int.ofNat 302485464957276, Int.negSucc 258821741905279, Int.ofNat 80299083464160, Int.ofNat 99949764070855, Int.negSucc 206639521274885,
    Int.ofNat 162014606180035, Int.negSucc 7967109921498, Int.negSucc 125469342040338, Int.ofNat 155460749322179, Int.negSucc 30208161611842, Int.negSucc 116342725245311, Int.ofNat 110588170780139, Int.ofNat 4609902810383,
    Int.negSucc 103871249395023, Int.ofNat 74470552620439, Int.ofNat 61835999432169, Int.negSucc 92208654520093, Int.negSucc 20993013349070, Int.ofNat 69145476983674, Int.negSucc 4093603437460, Int.negSucc 36134298228039,
    Int.ofNat 12735629507916, Int.ofNat 11514592273053, Int.negSucc 10601369652071, Int.ofNat 514507890410, Int.ofNat 4563216559224, Int.negSucc 2783921542908, Int.negSucc 377404345429, Int.ofNat 1054904323455,
    Int.negSucc 382362051732, Int.ofNat 32898895891, Int.ofNat 15567590101, Int.negSucc 39627874195, Int.ofNat 30967877353, Int.negSucc 10882353583, Int.ofNat 4079002748, Int.negSucc 1535892453,
    Int.ofNat 252091988, Int.negSucc 48787826, Int.ofNat 17262903, Int.ofNat 1183903, Int.ofNat 385023, Int.ofNat 15738, Int.ofNat 621, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 205000425702569, Int.negSucc 403380052291917, Int.ofNat 403000538720174, Int.negSucc 385176162548861, Int.ofNat 367741223422815, Int.negSucc 321625598391710, Int.ofNat 266930948821982, Int.negSucc 172292445811552,
    Int.ofNat 67038240399125, Int.ofNat 71910080885847, Int.negSucc 198462512377771, Int.ofNat 315081953554722, Int.negSucc 367590156894024, Int.ofNat 346598550798971, Int.negSucc 236443752369914, Int.ofNat 54721821329493,
    Int.ofNat 128582212130945, Int.negSucc 269677903614904, Int.ofNat 278738467074907, Int.negSucc 181006061284028, Int.ofNat 2101552395613, Int.ofNat 158754492402958, Int.negSucc 208817586742379, Int.ofNat 149887211932897,
    Int.ofNat 13179736808777, Int.negSucc 143665948327692, Int.ofNat 155460749322179, Int.negSucc 51932959766918, Int.negSucc 106692557076837, Int.ofNat 137152728232076, Int.negSucc 23865803276035, Int.negSucc 87052623699251,
    Int.ofNat 101846557307109, Int.ofNat 7654390317661, Int.negSucc 102461131672262, Int.ofNat 38513880435407, Int.ofNat 62439204677965, Int.negSucc 47250094799091, Int.negSucc 21845297680460, Int.ofNat 35490336390660,
    Int.negSucc 1435229098089, Int.negSucc 18690149675518, Int.ofNat 8052630462219, Int.ofNat 5673529663240, Int.negSucc 5396825755614, Int.ofNat 106880541399, Int.ofNat 1325291121522, Int.negSucc 552160763743,
    Int.ofNat 147447630619, Int.negSucc 25767277701, Int.negSucc 54391357515, Int.ofNat 42870032834, Int.negSucc 14977547523, Int.ofNat 7236274330, Int.negSucc 2761027322, Int.ofNat 424219828,
    Int.negSucc 110763972, Int.ofNat 34107787, Int.ofNat 2456105, Int.ofNat 850124, Int.ofNat 35557, Int.ofNat 1427, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1983416932228, Int.negSucc 9586232098227, Int.ofNat 27381171245335, Int.negSucc 56985878067467, Int.ofNat 95814968504668, Int.negSucc 146219647151080, Int.ofNat 196220447096536, Int.negSucc 251665366353432,
    Int.ofNat 285703535770999, Int.negSucc 309590790698937, Int.ofNat 283359135580050, Int.negSucc 231573734440087, Int.ofNat 118889154415654, Int.ofNat 4808720404953, Int.negSucc 144249940018005, Int.ofNat 235137076399034,
    Int.negSucc 256699992951601, Int.ofNat 194040284678340, Int.negSucc 50351371407961, Int.negSucc 90630150639614, Int.ofNat 199855005572153, Int.negSucc 190882666856116, Int.ofNat 89067192584871, Int.ofNat 53966032459081,
    Int.negSucc 168232699113127, Int.ofNat 145696383592976, Int.negSucc 30208161611842, Int.negSucc 106692557076837, Int.ofNat 152124466101473, Int.negSucc 39228161361806, Int.negSucc 91196645958054, Int.ofNat 114101313640864,
    Int.negSucc 23962206318253, Int.negSucc 92690283817227, Int.ofNat 86342065113909, Int.ofNat 35000176378653, Int.negSucc 85315994774944, Int.ofNat 7640569857255, Int.ofNat 54695650302626, Int.negSucc 22004250747936,
    Int.negSucc 23836198586754, Int.ofNat 17762694910329, Int.ofNat 5060995637130, Int.negSucc 7930499502182, Int.ofNat 1147318234458, Int.ofNat 1249348583373, Int.negSucc 764232937578, Int.ofNat 378270828681,
    Int.negSucc 86265715834, Int.negSucc 78318505734, Int.ofNat 52631737791, Int.negSucc 18761739493, Int.ofNat 12465733514, Int.negSucc 4658843292, Int.ofNat 672975497, Int.negSucc 234854081,
    Int.ofNat 64002254, Int.ofNat 4842736, Int.ofNat 1780888, Int.ofNat 76194, Int.ofNat 3109, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 129588994701163, Int.ofNat 252221394372712, Int.negSucc 260594504849195, Int.ofNat 253539278538246, Int.negSucc 256895160162473, Int.ofNat 240645081722750, Int.negSucc 225149074122324, Int.ofNat 185639908886299,
    Int.negSucc 135700744810143, Int.ofNat 64616391402892, Int.ofNat 19985245147008, Int.negSucc 103568907591010, Int.ofNat 183968904411070, Int.negSucc 220162575673527, Int.ofNat 224212959618247, Int.negSucc 155184944146552,
    Int.ofNat 56662826619731, Int.ofNat 70190414221678, Int.negSucc 164082210086356, Int.ofNat 187719125844561, Int.negSucc 138251970307489, Int.ofNat 11037408419916, Int.ofNat 102808030567872, Int.negSucc 163347438829884,
    Int.ofNat 120198479798321, Int.ofNat 10921533673747, Int.negSucc 116342725245311, Int.ofNat 137152728232076, Int.negSucc 39228161361806, Int.negSucc 97778000652985, Int.ofNat 119241706726458, Int.negSucc 26324742734269,
    Int.negSucc 79096090468721, Int.ofNat 101245893351011, Int.ofNat 2695717900816, Int.negSucc 98812567475676, Int.ofNat 41159510716878, Int.ofNat 58704663637989, Int.negSucc 43688849705338, Int.negSucc 20891503837613,
    Int.ofNat 26401632862696, Int.ofNat 1044519550549, Int.negSucc 9076165812789, Int.ofNat 3125088563826, Int.ofNat 444895753375, Int.negSucc 1082529076756, Int.ofNat 795069879536, Int.negSucc 148265397597,
    Int.negSucc 118896147789, Int.ofNat 53602695798, Int.negSucc 21039568420, Int.ofNat 20818108917, Int.negSucc 7383680338, Int.ofNat 1006138019, Int.negSucc 467106990, Int.ofNat 114197086,
    Int.ofNat 9084436, Int.ofNat 3542905, Int.ofNat 155016, Int.ofNat 6433, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30475890131622, Int.negSucc 50665180057437, Int.ofNat 46490491645577, Int.negSucc 21225546095823, Int.ofNat 2332041592323, Int.ofNat 37907651881784, Int.negSucc 69637888279643, Int.ofNat 118906283654175,
    Int.negSucc 153006715106352, Int.ofNat 192064065829665, Int.negSucc 204378231502268, Int.ofNat 200746821801530, Int.negSucc 162878876783760, Int.ofNat 94583920482501, Int.negSucc 9653417569271, Int.negSucc 88793180731429,
    Int.ofNat 151792844090817, Int.negSucc 182524777937926, Int.ofNat 139000441762237, Int.negSucc 51205047819238, Int.negSucc 56333484693581, Int.ofNat 142009715305097, Int.negSucc 140803742426230, Int.ofNat 75893120619213,
    Int.ofNat 42342309328761, Int.negSucc 128691414257638, Int.ofNat 110588170780139, Int.negSucc 23865803276035, Int.negSucc 91196645958054, Int.ofNat 119241706726458, Int.negSucc 22125163303295, Int.negSucc 71440496638496,
    Int.ofNat 91648682634032, Int.negSucc 20812634037936, Int.negSucc 84296033826500, Int.ofNat 66870176140533, Int.ofNat 41572885844397, Int.negSucc 58862199122319, Int.negSucc 6048793297175, Int.ofNat 30114313212910,
    Int.negSucc 7932581630336, Int.negSucc 7331357811355, Int.ofNat 6497579003440, Int.negSucc 1509318445931, Int.negSucc 1625884301379, Int.ofNat 1475016353565, Int.negSucc 175240618108, Int.negSucc 185665656263,
    Int.ofNat 35696257259, Int.negSucc 20403387332, Int.ofNat 33616677400, Int.negSucc 10996626661, Int.ofNat 1416749744, Int.negSucc 874303159, Int.ofNat 193970181, Int.ofNat 16228671,
    Int.ofNat 6699196, Int.ofNat 299698, Int.ofNat 12652, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 88774460515146, Int.negSucc 181617264157283, Int.ofNat 181000004575020, Int.negSucc 188045221994289, Int.ofNat 186603824669582, Int.negSucc 191174497509052, Int.ofNat 179844084739631, Int.negSucc 171655063228168,
    Int.ofNat 138640938347942, Int.negSucc 106621996583494, Int.ofNat 46033513062605, Int.ofNat 9611150732194, Int.negSucc 81438348886501, Int.ofNat 133434637898369, Int.negSucc 168737971554462, Int.ofNat 167707579173625,
    Int.negSucc 119083918142449, Int.ofNat 47615586583009, Int.ofNat 54784006778123, Int.negSucc 120702863296205, Int.ofNat 151570174379014, Int.negSucc 109634388341010, Int.ofNat 12649037814393, Int.ofNat 75538715633147,
    Int.negSucc 135532188797742, Int.ofNat 92816567415401, Int.ofNat 4609902810383, Int.negSucc 87052623699251, Int.ofNat 114101313640864, Int.negSucc 26324742734269, Int.negSucc 71440496638496, Int.ofNat 83778979140563,
    Int.negSucc 31632469280696, Int.negSucc 58703848885836, Int.ofNat 80062903352407, Int.ofNat 9075077956521, Int.negSucc 63617468668832, Int.ofNat 20092491361038, Int.ofNat 26555765296159, Int.negSucc 22340571786198,
    Int.negSucc 1682620405502, Int.ofNat 11603173672825, Int.negSucc 4917566266057, Int.negSucc 2542443974420, Int.ofNat 2479669480305, Int.negSucc 115433287909, Int.negSucc 287983605135, Int.negSucc 13624838852,
    Int.negSucc 15607229707, Int.ofNat 52329483640, Int.negSucc 15395512018, Int.ofNat 1876975002, Int.negSucc 1543878317, Int.ofNat 313998643, Int.ofNat 27632915, Int.ofNat 12049276,
    Int.ofNat 551058, Int.ofNat 23671, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 31594129173439, Int.ofNat 56318409829129, Int.negSucc 53142854828012, Int.ofNat 36680594881313, Int.negSucc 21919843647092, Int.negSucc 4002735683906, Int.ofNat 31212522171591, Int.negSucc 63564793223306,
    Int.ofNat 98996418141759, Int.negSucc 126917065708716, Int.ofNat 155944525176367, Int.negSucc 158492061873227, Int.ofNat 156998465062191, Int.negSucc 113592102802635, Int.ofNat 66236666683082, Int.ofNat 13825196320064,
    Int.negSucc 80885391553502, Int.ofNat 134528496917236, Int.negSucc 150881333029743, Int.ofNat 106709225634845, Int.negSucc 39177348513027, Int.negSucc 63064343433151, Int.ofNat 120121994991900, Int.negSucc 123829402205840,
    Int.ofNat 64659534547506, Int.ofNat 45084779336438, Int.negSucc 103871249395023, Int.ofNat 101846557307109, Int.negSucc 23962206318253, Int.negSucc 79096090468721, Int.ofNat 91648682634032, Int.negSucc 31632469280696,
    Int.negSucc 46381557016543, Int.ofNat 84113322071948, Int.negSucc 22497600529055, Int.negSucc 60389581935422, Int.ofNat 51060102942731, Int.ofNat 16688348253754, Int.negSucc 40665239548869, Int.ofNat 7668416885948,
    Int.ofNat 18373821100406, Int.negSucc 9777292486409, Int.negSucc 3943234021907, Int.ofNat 3823572440981, Int.ofNat 84055045934, Int.negSucc 431589105293, Int.negSucc 106630576353, Int.negSucc 6013153321,
    Int.ofNat 78291757202, Int.negSucc 20269443488, Int.ofNat 2336122045, Int.negSucc 2577006176, Int.ofNat 484975377, Int.ofNat 44882656, Int.ofNat 20628877, Int.ofNat 964352,
    Int.ofNat 42165, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 65154600100878, Int.ofNat 139835648446436, Int.negSucc 133205034590037, Int.ofNat 145000230602193, Int.negSucc 138862819852178, Int.ofNat 148872643730523, Int.negSucc 137820222137165, Int.ofNat 138214175492602,
    Int.negSucc 114768151593700, Int.ofNat 95860161761777, Int.negSucc 55006474663828, Int.ofNat 12677157672771, Int.ofNat 38294875301742, Int.negSucc 89979019650206, Int.ofNat 122501569297423, Int.negSucc 146152811731087,
    Int.ofNat 122322683051894, Int.negSucc 84141479725209, Int.ofNat 5327524498318, Int.ofNat 67430163258262, Int.negSucc 120067536129782, Int.ofNat 133107468428404, Int.negSucc 75736502218608, Int.negSucc 1626446724270,
    Int.ofNat 89686719925296, Int.negSucc 122902836031036, Int.ofNat 74470552620439, Int.ofNat 7654390317661, Int.negSucc 92690283817227, Int.ofNat 101245893351011, Int.negSucc 20812634037936, Int.negSucc 58703848885836,
    Int.ofNat 84113322071948, Int.negSucc 35543648655546, Int.negSucc 55939829831000, Int.ofNat 76327835416441, Int.ofNat 4896247054880, Int.negSucc 59237534577642, Int.ofNat 18960033618006, Int.ofNat 26101734387566,
    Int.negSucc 15639187903388, Int.negSucc 5815015690932, Int.ofNat 5444997488144, Int.ofNat 454608355136, Int.negSucc 614993462439, Int.negSucc 251031952647, Int.ofNat 8069231019, Int.ofNat 112279728674,
    Int.negSucc 25111423151, Int.ofNat 2725803537, Int.negSucc 4072352139, Int.ofNat 715471210, Int.ofNat 69591733, Int.ofNat 33638493, Int.ofNat 1607253, Int.ofNat 71553,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19597638751242, Int.negSucc 39244124984125, Int.ofNat 32072750741970, Int.negSucc 25555043002233, Int.ofNat 10027564661633, Int.ofNat 2878409235177, Int.negSucc 27409053136975, Int.ofNat 45109253624460,
    Int.negSucc 75713888497892, Int.ofNat 92209083034146, Int.negSucc 118559388317351, Int.ofNat 121411988023486, Int.negSucc 125306022575999, Int.ofNat 100163351186399, Int.negSucc 66172986078995, Int.ofNat 13431646579900,
    Int.ofNat 47012980708621, Int.negSucc 92579752039704, Int.ofNat 127000012439956, Int.negSucc 111082195456066, Int.ofNat 69190205017706, Int.ofNat 6598709855835, Int.negSucc 81978877737112, Int.ofNat 113516960000631,
    Int.negSucc 102095500749296, Int.ofNat 24999438494028, Int.ofNat 61835999432169, Int.negSucc 102461131672262, Int.ofNat 86342065113909, Int.ofNat 2695717900816, Int.negSucc 84296033826500, Int.ofNat 80062903352407,
    Int.negSucc 22497600529055, Int.negSucc 55939829831000, Int.ofNat 86083545776108, Int.negSucc 3029852300163, Int.negSucc 73208152885179, Int.ofNat 29231725458705, Int.ofNat 33445178236706, Int.negSucc 21607847478309,
    Int.negSucc 7957497714354, Int.ofNat 7192905511654, Int.ofNat 982899157146, Int.negSucc 827118288537, Int.negSucc 445175184903, Int.ofNat 25323536576, Int.ofNat 154006064595, Int.negSucc 29310208377,
    Int.ofNat 2973433670, Int.negSucc 6100273214, Int.ofNat 1009302709, Int.ofNat 103075152, Int.ofNat 52273845, Int.ofNat 2552697, Int.ofNat 115747, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48871483621689, Int.negSucc 102330261411082, Int.ofNat 99509359102134, Int.negSucc 104845211641619, Int.ofNat 102821524165809, Int.negSucc 105696357300020, Int.ofNat 101487896068773, Int.negSucc 96409310546134,
    Int.ofNat 85406123397466, Int.negSucc 66000615333956, Int.ofNat 44283402299925, Int.negSucc 8176075490322, Int.negSucc 21909595736669, Int.ofNat 64676614265035, Int.negSucc 88132570461217, Int.ofNat 110402046320842,
    Int.negSucc 102951539014765, Int.ofNat 75832583737460, Int.negSucc 29621535288142, Int.negSucc 36018965813131, Int.ofNat 79990002900451, Int.negSucc 111642475079397, Int.ofNat 89500793459711, Int.negSucc 31364063350977,
    Int.negSucc 35713102209057, Int.ofNat 100044004215757, Int.negSucc 92208654520093, Int.ofNat 38513880435407, Int.ofNat 35000176378653, Int.negSucc 98812567475676, Int.ofNat 66870176140533, Int.ofNat 9075077956521,
    Int.negSucc 60389581935422, Int.ofNat 76327835416441, Int.negSucc 3029852300163, Int.negSucc 78412671854523, Int.ofNat 35365514938256, Int.ofNat 38768229155982, Int.negSucc 26528005325638, Int.negSucc 9992906185153,
    Int.ofNat 8841452138080, Int.ofNat 1598971958605, Int.negSucc 1047402731057, Int.negSucc 674566706018, Int.ofNat 43711584238, Int.ofNat 201682769196, Int.negSucc 32312232642, Int.ofNat 3022080771,
    Int.negSucc 8671052411, Int.ofNat 1362937156, Int.ofNat 145924750, Int.ofNat 77451967, Int.ofNat 3865512, Int.ofNat 178581, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8343338373034, Int.ofNat 22579590072322, Int.negSucc 11938878292423, Int.ofNat 13086882740638, Int.ofNat 2580040150621, Int.negSucc 6456987444075, Int.ofNat 26765386260689, Int.negSucc 35299609732073,
    Int.ofNat 57324153055386, Int.negSucc 67712610122957, Int.ofNat 83826501135369, Int.negSucc 89202096638407, Int.ofNat 87180989210460, Int.negSucc 78129273071998, Int.ofNat 48140594060522, Int.negSucc 21145946711710,
    Int.negSucc 28607718692527, Int.ofNat 58393785044518, Int.negSucc 90489111686194, Int.ofNat 90833795943976, Int.negSucc 63150936198258, Int.ofNat 22450027454602, Int.ofNat 45736777285373, Int.negSucc 77025924712713,
    Int.ofNat 89541264452191, Int.negSucc 54094334741422, Int.negSucc 20993013349070, Int.ofNat 62439204677965, Int.negSucc 85315994774944, Int.ofNat 41159510716878, Int.ofNat 41572885844397, Int.negSucc 63617468668832,
    Int.ofNat 51060102942731, Int.ofNat 4896247054880, Int.negSucc 73208152885179, Int.ofNat 35365514938256, Int.ofNat 40717723097257, Int.negSucc 29316199115248, Int.negSucc 11466393788024, Int.ofNat 10133973322463,
    Int.ofNat 2185395661434, Int.negSucc 1248799864439, Int.negSucc 911716396706, Int.ofNat 60998014611, Int.ofNat 251841443108, Int.negSucc 33806098775, Int.ofNat 2851192968, Int.negSucc 11705074162,
    Int.ofNat 1763641450, Int.ofNat 197567614, Int.ofNat 109463077, Int.ofNat 5583518, Int.ofNat 262912, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 35181778016750, Int.ofNat 68590482920145, Int.negSucc 71359372868164, Int.ofNat 69381809674929, Int.negSucc 73073307496617, Int.ofNat 68438134692465, Int.negSucc 71567837659215, Int.ofNat 60750061540881,
    Int.negSucc 60452378361512, Int.ofNat 40008776985972, Int.negSucc 33078749155695, Int.ofNat 2802249119066, Int.ofNat 11308874962557, Int.negSucc 43435249227099, Int.ofNat 58395983036665, Int.negSucc 73793904286478,
    Int.ofNat 76012857436750, Int.negSucc 55210366131482, Int.ofNat 35258486510773, Int.ofNat 15779682479800, Int.negSucc 43100780380420, Int.ofNat 75022176606828, Int.negSucc 73278037359533, Int.ofNat 37199481779695,
    Int.negSucc 1315717252120, Int.negSucc 59125355818061, Int.ofNat 69145476983674, Int.negSucc 47250094799091, Int.ofNat 7640569857255, Int.ofNat 58704663637989, Int.negSucc 58862199122319, Int.ofNat 20092491361038,
    Int.ofNat 16688348253754, Int.negSucc 59237534577642, Int.ofNat 29231725458705, Int.ofNat 38768229155982, Int.negSucc 29316199115248, Int.negSucc 12005506191858, Int.ofNat 10845842246931, Int.ofNat 2608745614346,
    Int.negSucc 1403043730132, Int.negSucc 1120443507079, Int.ofNat 75281165270, Int.ofNat 299574741268, Int.negSucc 33855417623, Int.ofNat 2490569083, Int.negSucc 15015778597, Int.ofNat 2189062588,
    Int.ofNat 255928922, Int.ofNat 147622433, Int.ofNat 7696201, Int.ofNat 369498, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2811963099333, Int.negSucc 14265632810254, Int.ofNat 2700666671077, Int.negSucc 8051644343609, Int.negSucc 6148953437167, Int.ofNat 4683489352693, Int.negSucc 20644398174079, Int.ofNat 23453532270072,
    Int.negSucc 38604288011064, Int.ofNat 44823421056514, Int.negSucc 53837651972183, Int.ofNat 60101729941168, Int.negSucc 55384630690218, Int.ofNat 55887880677386, Int.negSucc 32092994310692, Int.ofNat 22309010141830,
    Int.ofNat 14366713290901, Int.negSucc 30306904617901, Int.ofNat 55434877125887, Int.negSucc 61760565896770, Int.ofNat 46447677936742, Int.negSucc 30719425318119, Int.negSucc 17874118560259, Int.ofNat 38739546764428,
    Int.negSucc 58959526844348, Int.ofNat 50188232727554, Int.negSucc 4093603437460, Int.negSucc 21845297680460, Int.ofNat 54695650302626, Int.negSucc 43688849705338, Int.negSucc 6048793297175, Int.ofNat 26555765296159,
    Int.negSucc 40665239548869, Int.ofNat 18960033618006, Int.ofNat 33445178236706, Int.negSucc 26528005325638, Int.negSucc 11466393788024, Int.ofNat 10845842246931, Int.ofNat 2763272444333, Int.negSucc 1486764655776,
    Int.negSucc 1264104275884, Int.ofNat 85298211900, Int.ofNat 339252060171, Int.negSucc 32910207879, Int.ofNat 2020661953, Int.negSucc 18315728910, Int.ofNat 2608676874, Int.ofNat 317333884,
    Int.ofNat 190031331, Int.ofNat 10126580, Int.ofNat 495905, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23025574440155, Int.negSucc 42493379128265, Int.ofNat 46706407998099, Int.negSucc 42713378362838, Int.ofNat 47910462618258, Int.negSucc 41727245308061, Int.ofNat 47309100817516, Int.negSucc 36746483288467,
    Int.ofNat 41054593374089, Int.negSucc 24309870849864, Int.ofNat 24978824605988, Int.negSucc 2541859179597, Int.negSucc 2034981039419, Int.ofNat 24647995574590, Int.negSucc 32746665559842, Int.ofNat 43904021637558,
    Int.negSucc 48949940117614, Int.ofNat 36589058911428, Int.negSucc 31143687300171, Int.negSucc 2194715898488, Int.ofNat 15877386719016, Int.negSucc 41369645625842, Int.ofNat 46696550783049, Int.negSucc 30680757994017,
    Int.ofNat 16811368856161, Int.ofNat 24270847760409, Int.negSucc 36134298228039, Int.ofNat 35490336390660, Int.negSucc 22004250747936, Int.negSucc 20891503837613, Int.ofNat 30114313212910, Int.negSucc 22340571786198,
    Int.ofNat 7668416885948, Int.ofNat 26101734387566, Int.negSucc 21607847478309, Int.negSucc 9992906185153, Int.ofNat 10133973322463, Int.ofNat 2608745614346, Int.negSucc 1486764655776, Int.negSucc 1315365036122,
    Int.ofNat 90415994160, Int.ofNat 365594072679, Int.negSucc 31669309767, Int.ofNat 1556296331, Int.negSucc 21251094877, Int.ofNat 2987115016, Int.ofNat 376751537, Int.ofNat 233561936,
    Int.ofNat 12723139, Int.ofNat 635776, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 1631570848185, Int.ofNat 11289472783531, Int.negSucc 1589318403095, Int.ofNat 7601065718453, Int.ofNat 3465843846902, Int.negSucc 7132693093, Int.ofNat 11730554953282, Int.negSucc 11393009200449,
    Int.ofNat 22024197627124, Int.negSucc 24838243605254, Int.ofNat 31057593541859, Int.negSucc 35674490074370, Int.ofNat 32982397260891, Int.negSucc 36247172883883, Int.ofNat 21548792579005, Int.negSucc 19819503708376,
    Int.negSucc 3463508354042, Int.ofNat 10542734198585, Int.negSucc 28596634962266, Int.ofNat 34756375511036, Int.negSucc 29943435031596, Int.ofNat 26516165086512, Int.ofNat 1074364059792, Int.negSucc 11935326937684,
    Int.ofNat 30336832506595, Int.negSucc 32407007923799, Int.ofNat 12735629507916, Int.negSucc 1435229098089, Int.negSucc 23836198586754, Int.ofNat 26401632862696, Int.negSucc 7932581630336, Int.negSucc 1682620405502,
    Int.ofNat 18373821100406, Int.negSucc 15639187903388, Int.negSucc 7957497714354, Int.ofNat 8841452138080, Int.ofNat 2185395661434, Int.negSucc 1403043730132, Int.negSucc 1264104275884, Int.ofNat 90415994160,
    Int.ofNat 374830855197, Int.negSucc 30831711348, Int.ofNat 1216982133, Int.negSucc 23461129257, Int.ofNat 3288887606, Int.ofNat 428404649, Int.ofNat 274142740, Int.ofNat 15267767,
    Int.ofNat 778826, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13277310966781, Int.ofNat 24459552602717, Int.negSucc 27061733303454, Int.ofNat 24688784970476, Int.negSucc 28171521497215, Int.ofNat 24390443542974, Int.negSucc 28596742564854, Int.ofNat 22074331990629,
    Int.negSucc 26171578649934, Int.ofNat 15838555437845, Int.negSucc 18366161270473, Int.ofNat 4457427071430, Int.negSucc 3943923737798, Int.negSucc 10532326523521, Int.ofNat 14189532084463, Int.negSucc 22795447517234,
    Int.ofNat 26955654649790, Int.negSucc 22547709578511, Int.ofNat 22664404505274, Int.negSucc 5030084465498, Int.negSucc 603034130031, Int.ofNat 17711876452994, Int.negSucc 23215252897309, Int.ofNat 20210491478682,
    Int.negSucc 17308099454029, Int.negSucc 3891077037477, Int.ofNat 11514592273053, Int.negSucc 18690149675518, Int.ofNat 17762694910329, Int.ofNat 1044519550549, Int.negSucc 7331357811355, Int.ofNat 11603173672825,
    Int.negSucc 9777292486409, Int.negSucc 5815015690932, Int.ofNat 7192905511654, Int.ofNat 1598971958605, Int.negSucc 1248799864439, Int.negSucc 1120443507079, Int.ofNat 85298211900, Int.ofNat 365594072679,
    Int.negSucc 30831711348, Int.ofNat 1092733105, Int.negSucc 24649707776, Int.ofNat 3483650259, Int.ofNat 466663219, Int.ofNat 307341803, Int.ofNat 17502075, Int.ofNat 911796,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1998574065645, Int.negSucc 9502093382037, Int.ofNat 3109945135953, Int.negSucc 7566039596280, Int.ofNat 407844215003, Int.negSucc 3493945447727, Int.negSucc 4096207321070, Int.ofNat 2811522301223,
    Int.negSucc 9934157205895, Int.ofNat 10719768901176, Int.negSucc 15605032760440, Int.ofNat 18081122547420, Int.negSucc 18232594188529, Int.ofNat 20942957017097, Int.negSucc 14364633188296, Int.ofNat 15074564636850,
    Int.negSucc 2828679886064, Int.ofNat 193248555929, Int.ofNat 11304622239597, Int.negSucc 15452307859887, Int.ofNat 16677584851313, Int.negSucc 17631500125791, Int.ofNat 5730873880393, Int.negSucc 1405183843143,
    Int.negSucc 10836680375177, Int.ofNat 14862206508617, Int.negSucc 10601369652071, Int.ofNat 8052630462219, Int.ofNat 5060995637130, Int.negSucc 9076165812789, Int.ofNat 6497579003440, Int.negSucc 4917566266057,
    Int.negSucc 3943234021907, Int.ofNat 5444997488144, Int.ofNat 982899157146, Int.negSucc 1047402731057, Int.negSucc 911716396706, Int.ofNat 75281165270, Int.ofNat 339252060171, Int.negSucc 31669309767,
    Int.ofNat 1216982133, Int.negSucc 24649707776, Int.ofNat 3550972688, Int.ofNat 487038436, Int.ofNat 329145635, Int.ofNat 19168939, Int.ofNat 1020343, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6600080974983, Int.negSucc 12802973201465, Int.ofNat 13595396197433, Int.negSucc 13140627922823, Int.ofNat 14585467062588, Int.negSucc 13443589360050, Int.ofNat 15541531677803, Int.negSucc 12953367318321,
    Int.ofNat 15346715999822, Int.negSucc 10625530483363, Int.ofNat 12551524043748, Int.negSucc 5575080199454, Int.ofNat 6072496906072, Int.ofNat 1964162861844, Int.negSucc 3415645056278, Int.ofNat 9505221729015,
    Int.negSucc 12107800062627, Int.ofNat 12369860379006, Int.negSucc 13841893798298, Int.ofNat 6846990781453, Int.negSucc 5179337888429, Int.negSucc 4181545488845, Int.ofNat 7762260005928, Int.negSucc 10043303248881,
    Int.ofNat 11159833661550, Int.negSucc 3495755022659, Int.ofNat 514507890410, Int.ofNat 5673529663240, Int.negSucc 7930499502182, Int.ofNat 3125088563826, Int.negSucc 1509318445931, Int.negSucc 2542443974420,
    Int.ofNat 3823572440981, Int.ofNat 454608355136, Int.negSucc 827118288537, Int.negSucc 674566706018, Int.ofNat 60998014611, Int.ofNat 299574741268, Int.negSucc 32910207879, Int.ofNat 1556296331,
    Int.negSucc 23461129257, Int.ofNat 3483650259, Int.ofNat 487038436, Int.ofNat 336749416, Int.ofNat 20060518, Int.ofNat 1091530, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2283655983338, Int.ofNat 7492979258996, Int.negSucc 4149631373235, Int.ofNat 6624976137620, Int.negSucc 2848991235188, Int.ofNat 4728210243118, Int.negSucc 582949355345, Int.ofNat 1614797422197,
    Int.ofNat 2577965782002, Int.negSucc 2635037111176, Int.ofNat 6111903460368, Int.negSucc 7245983536223, Int.ofNat 8783026781124, Int.negSucc 10440897166061, Int.ofNat 8797190475156, Int.negSucc 9842946381350,
    Int.ofNat 4870036485784, Int.negSucc 4192988540179, Int.negSucc 1888899576779, Int.ofNat 4152423936131, Int.negSucc 7033768129827, Int.ofNat 8867962229321, Int.negSucc 5726198105132, Int.ofNat 4946801686933,
    Int.ofNat 894343530137, Int.negSucc 3447753817743, Int.ofNat 4563216559224, Int.negSucc 5396825755614, Int.ofNat 1147318234458, Int.ofNat 444895753375, Int.negSucc 1625884301379, Int.ofNat 2479669480305,
    Int.ofNat 84055045934, Int.negSucc 614993462439, Int.negSucc 445175184903, Int.ofNat 43711584238, Int.ofNat 251841443108, Int.negSucc 33855417623, Int.ofNat 2020661953, Int.negSucc 21251094877,
    Int.ofNat 3288887606, Int.ofNat 466663219, Int.ofNat 329145635, Int.ofNat 20060518, Int.ofNat 1116337, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2607842132786, Int.ofNat 5574972909953, Int.negSucc 5500672472844, Int.ofNat 5935427435189, Int.negSucc 6278957776932, Int.ofNat 6497579182575, Int.negSucc 7290162342284, Int.ofNat 6915242116433,
    Int.negSucc 8027373933732, Int.ofNat 6651498166429, Int.negSucc 7736640226461, Int.ofNat 5109413083568, Int.negSucc 5642186403333, Int.ofNat 2012101518569, Int.negSucc 1536371161470, Int.negSucc 2014429973142,
    Int.ofNat 3429584000593, Int.negSucc 5123856488807, Int.ofNat 6558003366016, Int.negSucc 5067441657185, Int.ofNat 5194846356589, Int.negSucc 1441874960911, Int.negSucc 80061078848, Int.ofNat 2622080749025,
    Int.negSucc 4230184763691, Int.ofNat 2961461508533, Int.negSucc 2783921542908, Int.ofNat 106880541399, Int.ofNat 1249348583373, Int.negSucc 1082529076756, Int.ofNat 1475016353565, Int.negSucc 115433287909,
    Int.negSucc 431589105293, Int.negSucc 251031952647, Int.ofNat 25323536576, Int.ofNat 201682769196, Int.negSucc 33806098775, Int.ofNat 2490569083, Int.negSucc 18315728910, Int.ofNat 2987115016,
    Int.ofNat 428404649, Int.ofNat 307341803, Int.ofNat 19168939, Int.ofNat 1091530, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2054247039106, Int.negSucc 5331490068273, Int.ofNat 3960595444582, Int.negSucc 5049303423695, Int.ofNat 3475215922893, Int.negSucc 4372630845044, Int.ofNat 2549522648590, Int.negSucc 3124419951396,
    Int.ofNat 1094406063230, Int.negSucc 1181368574824, Int.negSucc 827479412503, Int.ofNat 1322236649299, Int.negSucc 2831891587623, Int.ofNat 3771540209619, Int.negSucc 4145232176772, Int.ofNat 5054919104839,
    Int.negSucc 3875225589523, Int.ofNat 4088121544764, Int.negSucc 1747862497725, Int.ofNat 923894176963, Int.ofNat 1123756936788, Int.negSucc 2435410846616, Int.ofNat 2586438574285, Int.negSucc 3173005522541,
    Int.ofNat 1530682454213, Int.negSucc 844480020335, Int.negSucc 377404345429, Int.ofNat 1325291121522, Int.negSucc 764232937578, Int.ofNat 795069879536, Int.negSucc 175240618108, Int.negSucc 287983605135,
    Int.negSucc 106630576353, Int.ofNat 8069231019, Int.ofNat 154006064595, Int.negSucc 32312232642, Int.ofNat 2851192968, Int.negSucc 15015778597, Int.ofNat 2608676874, Int.ofNat 376751537,
    Int.ofNat 274142740, Int.ofNat 17502075, Int.ofNat 1020343, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 406283776731, Int.negSucc 1228364237016, Int.ofNat 989620352442, Int.negSucc 1507058564044, Int.ofNat 1502776877549, Int.negSucc 2018798941017, Int.ofNat 2279454509020, Int.negSucc 2646952587358,
    Int.ofNat 3145171481557, Int.negSucc 3171472042877, Int.ofNat 3779943804509, Int.negSucc 3272674194208, Int.ofNat 3746810577889, Int.negSucc 2635103643033, Int.ofNat 2680445208540, Int.negSucc 1186409772243,
    Int.ofNat 650041015376, Int.ofNat 632537759584, Int.negSucc 1528355462808, Int.ofNat 1884900131638, Int.negSucc 2531555197645, Int.ofNat 1762094340272, Int.negSucc 1622304492145, Int.ofNat 510568508881,
    Int.ofNat 232822448870, Int.negSucc 549418202809, Int.ofNat 1054904323455, Int.negSucc 552160763743, Int.ofNat 378270828681, Int.negSucc 148265397597, Int.negSucc 185665656263, Int.negSucc 13624838852,
    Int.negSucc 6013153321, Int.ofNat 112279728674, Int.negSucc 29310208377, Int.ofNat 3022080771, Int.negSucc 11705074162, Int.ofNat 2189062588, Int.ofNat 317333884, Int.ofNat 233561936,
    Int.ofNat 15267767, Int.ofNat 911796, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 1298550568547, Int.ofNat 2989991483782, Int.negSucc 2588721240564, Int.ofNat 2990148802975, Int.negSucc 2537733506545, Int.ofNat 2928138890782, Int.negSucc 2371014247745, Int.ofNat 2688251149925,
    Int.negSucc 1987145737946, Int.ofNat 2133553556147, Int.negSucc 1303129523755, Int.ofNat 1180667408285, Int.negSucc 334740262190, Int.negSucc 83780741105, Int.ofNat 718240103735, Int.negSucc 1307014033739,
    Int.ofNat 1467932785224, Int.negSucc 1934504012570, Int.ofNat 1522194807079, Int.negSucc 1557705167106, Int.ofNat 835163327079, Int.negSucc 400421172403, Int.negSucc 87275701867, Int.ofNat 617906052578,
    Int.negSucc 545124856181, Int.ofNat 701033903883, Int.negSucc 382362051732, Int.ofNat 147447630619, Int.negSucc 86265715834, Int.negSucc 118896147789, Int.ofNat 35696257259, Int.negSucc 15607229707,
    Int.ofNat 78291757202, Int.negSucc 25111423151, Int.ofNat 2973433670, Int.negSucc 8671052411, Int.ofNat 1763641450, Int.ofNat 255928922, Int.ofNat 190031331, Int.ofNat 12723139,
    Int.ofNat 778826, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 535039827573, Int.negSucc 826129203541, Int.ofNat 993396013062, Int.negSucc 691254819743, Int.ofNat 758657931233, Int.negSucc 418294056534, Int.ofNat 360352582164, Int.negSucc 14711377310,
    Int.negSucc 183014081109, Int.ofNat 476614432805, Int.negSucc 793909705226, Int.ofNat 953024401715, Int.negSucc 1310982019675, Int.ofNat 1252823861921, Int.negSucc 1513497509060, Int.ofNat 1212606808520,
    Int.negSucc 1232428921115, Int.ofNat 785748174235, Int.negSucc 523558541573, Int.ofNat 149241655847, Int.ofNat 245926389642, Int.negSucc 346337725890, Int.ofNat 599500362361, Int.negSucc 444942769687,
    Int.ofNat 399078151480, Int.negSucc 236913618267, Int.ofNat 32898895891, Int.negSucc 25767277701, Int.negSucc 78318505734, Int.ofNat 53602695798, Int.negSucc 20403387332, Int.ofNat 52329483640,
    Int.negSucc 20269443488, Int.ofNat 2725803537, Int.negSucc 6100273214, Int.ofNat 1362937156, Int.ofNat 197567614, Int.ofNat 147622433, Int.ofNat 10126580, Int.ofNat 635776,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 341282977131, Int.negSucc 767506978345, Int.ofNat 715701162467, Int.negSucc 843906533563, Int.ofNat 806035842765, Int.negSucc 975253530091, Int.ofNat 924910965921, Int.negSucc 1115315492993,
    Int.ofNat 1022224849010, Int.negSucc 1192433730714, Int.ofNat 1031279323905, Int.negSucc 1122654719715, Int.ofNat 889440866985, Int.negSucc 847108354940, Int.ofNat 577480416831, Int.negSucc 388856646453,
    Int.ofNat 160678217724, Int.ofNat 108710610818, Int.negSucc 210517381864, Int.ofNat 426755971290, Int.negSucc 379006158179, Int.ofNat 424584763941, Int.negSucc 306896026687, Int.ofNat 190919603310,
    Int.negSucc 120398672031, Int.negSucc 16677437070, Int.ofNat 15567590101, Int.negSucc 54391357515, Int.ofNat 52631737791, Int.negSucc 21039568420, Int.ofNat 33616677400, Int.negSucc 15395512018,
    Int.ofNat 2336122045, Int.negSucc 4072352139, Int.ofNat 1009302709, Int.ofNat 145924750, Int.ofNat 109463077, Int.ofNat 7696201, Int.ofNat 495905, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 462724598452, Int.ofNat 830631206721, Int.negSucc 916592867405, Int.ofNat 814323185228, Int.negSucc 883179525367, Int.ofNat 770457175019, Int.negSucc 806830442010, Int.ofNat 680387787613,
    Int.negSucc 665003066865, Int.ofNat 526917071112, Int.negSucc 445014650232, Int.ofNat 308304142987, Int.negSucc 162872166449, Int.ofNat 52975976712, Int.ofNat 123115735538, Int.negSucc 176733855166,
    Int.ofNat 322468757856, Int.negSucc 306003589263, Int.ofNat 359900793071, Int.negSucc 294149860769, Int.ofNat 240498371269, Int.negSucc 174646936625, Int.ofNat 68443179110, Int.negSucc 39513737826,
    Int.negSucc 33415682647, Int.ofNat 35018906000, Int.negSucc 39627874195, Int.ofNat 42870032834, Int.negSucc 18761739493, Int.ofNat 20818108917, Int.negSucc 10996626661, Int.ofNat 1876975002,
    Int.negSucc 2577006176, Int.ofNat 715471210, Int.ofNat 103075152, Int.ofNat 77451967, Int.ofNat 5583518, Int.ofNat 369498, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 158754561358, Int.negSucc 315834173857, Int.ofNat 299846614371, Int.negSucc 275879718928, Int.ofNat 246744212607, Int.negSucc 196492879850, Int.ofNat 159321172970, Int.negSucc 82001759791,
    Int.ofNat 43849031316, Int.ofNat 54167296876, Int.negSucc 83646609531, Int.ofNat 185460432365, Int.negSucc 195703839685, Int.ofNat 274844183629, Int.negSucc 259319685013, Int.ofNat 288943629428,
    Int.negSucc 251369059708, Int.ofNat 221006716462, Int.negSucc 176931817797, Int.ofNat 106254733821, Int.negSucc 74273701611, Int.ofNat 6736440125, Int.ofNat 6367297799, Int.negSucc 34941351020,
    Int.ofNat 37983196100, Int.negSucc 29350307828, Int.ofNat 30967877353, Int.negSucc 14977547523, Int.ofNat 12465733514, Int.negSucc 7383680338, Int.ofNat 1416749744, Int.negSucc 1543878317,
    Int.ofNat 484975377, Int.ofNat 69591733, Int.ofNat 52273845, Int.ofNat 3865512, Int.ofNat 262912, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56293668503, Int.negSucc 87819227272, Int.ofNat 122222960753, Int.negSucc 106118445348, Int.ofNat 148849382647, Int.negSucc 138742437206, Int.ofNat 185425931833, Int.negSucc 177405264672,
    Int.ofNat 220095801479, Int.negSucc 209724409340, Int.ofNat 237709654309, Int.negSucc 221420945016, Int.ofNat 224457422362, Int.negSucc 201487404599, Int.ofNat 175485105646, Int.negSucc 149171687440,
    Int.ofNat 101673790718, Int.negSucc 78313202242, Int.ofNat 28395065440, Int.negSucc 13190805945, Int.negSucc 18249192339, Int.ofNat 25035538107, Int.negSucc 30067963598, Int.ofNat 31965684420,
    Int.negSucc 21301755731, Int.ofNat 20427043004, Int.negSucc 10882353583, Int.ofNat 7236274330, Int.negSucc 4658843292, Int.ofNat 1006138019, Int.negSucc 874303159, Int.ofNat 313998643,
    Int.ofNat 44882656, Int.ofNat 33638493, Int.ofNat 2552697, Int.ofNat 178581, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 92248799104, Int.ofNat 194853884677, Int.negSucc 185082664645, Int.ofNat 194520401196, Int.negSucc 185523679509, Int.ofNat 191218541516, Int.negSucc 182200469649, Int.ofNat 180498681811,
    Int.negSucc 170265302108, Int.ofNat 157893319098, Int.negSucc 145638248611, Int.ofNat 121608769349, Int.negSucc 107664036178, Int.ofNat 75187815480, Int.negSucc 61267327198, Int.ofNat 28143650016,
    Int.negSucc 16650327487, Int.negSucc 7450485875, Int.ofNat 14817460185, Int.negSucc 23858195776, Int.ofNat 27026110129, Int.negSucc 23091887337, Int.ofNat 23062650279, Int.negSucc 14740958980,
    Int.ofNat 12502029641, Int.negSucc 7261175274, Int.ofNat 4079002748, Int.negSucc 2761027322, Int.ofNat 672975497, Int.negSucc 467106990, Int.ofNat 193970181, Int.ofNat 27632915,
    Int.ofNat 20628877, Int.ofNat 1607253, Int.ofNat 115747, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 58065108383, Int.negSucc 119412814797, Int.ofNat 113218906758, Int.negSucc 114056712909, Int.ofNat 104274276965, Int.negSucc 102851770716, Int.ofNat 88947194489, Int.negSucc 85333972217,
    Int.ofNat 67509603168, Int.negSucc 61962088357, Int.ofNat 41773085666, Int.negSucc 35002083981, Int.ofNat 15563129951, Int.negSucc 8762613451, Int.negSucc 5970961143, Int.ofNat 11449511520,
    Int.negSucc 18456417916, Int.ofNat 21643299778, Int.negSucc 20828064264, Int.ofNat 21507462315, Int.negSucc 16180159552, Int.ofNat 14843784207, Int.negSucc 9570230359, Int.ofNat 7171183792,
    Int.negSucc 4472242393, Int.ofNat 2233304914, Int.negSucc 1535892453, Int.ofNat 424219828, Int.negSucc 234854081, Int.ofNat 114197086, Int.ofNat 16228671, Int.ofNat 12049276,
    Int.ofNat 964352, Int.ofNat 71553, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r1_e0_M : List (List Int) := bx_LHA_2_r1_e0_p0 ++ bx_LHA_2_r1_e0_p1 ++ bx_LHA_2_r1_e0_p2 ++ bx_LHA_2_r1_e0_p3 ++ bx_LHA_2_r1_e0_p4 ++ bx_LHA_2_r1_e0_p5 ++ bx_LHA_2_r1_e0_p6
private def bx_LHA_2_r1_e0 : List (List Int) × Nat := (bx_LHA_2_r1_e0_M, 976609692418)
private def bx_LHA_2_r1 : List (List (List Int) × Nat) := [bx_LHA_2_r1_e0]

private def bx_LHA_2_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 20263640260847535857, Int.ofNat 19433580241163815044, Int.ofNat 23146773030800508242, Int.negSucc 47081309403092175051, Int.ofNat 33422971132873670264, Int.ofNat 884845441761292789, Int.negSucc 25407507868124471950, Int.ofNat 25952183086505047090,
    Int.negSucc 11183717006776697035, Int.negSucc 2817778288763799758, Int.ofNat 8050181750766766129, Int.negSucc 6514450327572784909, Int.ofNat 3300013646260953935, Int.negSucc 1198923006905187267, Int.ofNat 359413005807358318, Int.negSucc 106131424209423653,
    Int.ofNat 24160511249085607, Int.ofNat 2587807861677960, Int.negSucc 3690287129079975, Int.negSucc 570891638463567, Int.ofNat 1425634427292942, Int.negSucc 120837947706493, Int.negSucc 562063784075466, Int.ofNat 194511802063533,
    Int.ofNat 217024418341668, Int.negSucc 145510764609290, Int.negSucc 77113177197929, Int.ofNat 90144234624150, Int.ofNat 19117369852636, Int.negSucc 49564108937282, Int.ofNat 4806975920755, Int.ofNat 25804587483278,
    Int.negSucc 12369157224988, Int.negSucc 14610554789875, Int.ofNat 13116630908551, Int.ofNat 9715134149679, Int.negSucc 12413588182896, Int.negSucc 6395802284731, Int.ofNat 10943918494046, Int.ofNat 3013316854977,
    Int.negSucc 8024938505474, Int.negSucc 166449514103, Int.ofNat 4363049024439, Int.negSucc 1302135642155, Int.negSucc 1369491959000, Int.ofNat 1391059242691, Int.negSucc 252025678818, Int.negSucc 719532694957,
    Int.ofNat 622164020397, Int.ofNat 49600612444, Int.negSucc 305488212481, Int.ofNat 152189929778, Int.negSucc 8644680368, Int.negSucc 40429854461, Int.ofNat 43536908434, Int.negSucc 20753837619,
    Int.ofNat 1570845454, Int.ofNat 2995280860, Int.negSucc 2743062997, Int.ofNat 1791430117, Int.negSucc 649522637, Int.ofNat 215998009, Int.negSucc 63592772, Int.ofNat 6989249,
    Int.negSucc 1363639, Int.negSucc 333992, Int.ofNat 317340, Int.negSucc 19658, Int.ofNat 35214, Int.ofNat 687, Int.ofNat 1749, Int.ofNat 77,
    Int.ofNat 49, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19433580241163815044, Int.negSucc 3534940127844137664, Int.negSucc 65416202270928578449, Int.ofNat 97210999430302182868, Int.negSucc 61287926903050375513, Int.negSucc 7678230647102799979, Int.ofNat 53037585056654782605, Int.negSucc 50965389529546303899,
    Int.ofNat 20576240315601378295, Int.ofNat 6725014762336076152, Int.negSucc 16301953026755722937, Int.ofNat 12818399528886261259, Int.negSucc 6377790344160867703, Int.ofNat 2283007495112885545, Int.negSucc 678838578412207616, Int.ofNat 200762625588461289,
    Int.negSucc 44834528365970216, Int.negSucc 6020095256647115, Int.ofNat 7298001910160069, Int.ofNat 1279060211905521, Int.negSucc 2841760547254285, Int.ofNat 193640915902516, Int.ofNat 1133584965027349, Int.negSucc 375084883600205,
    Int.negSucc 439547019770631, Int.ofNat 284194257507463, Int.ofNat 157130344768869, Int.negSucc 176192820884827, Int.negSucc 42875269170728, Int.ofNat 99764322419058, Int.negSucc 6078684822800, Int.negSucc 53967660117471,
    Int.ofNat 25759495741972, Int.ofNat 30585827068350, Int.negSucc 29268938764050, Int.negSucc 19273124373081, Int.ofNat 25693812846438, Int.ofNat 10668577344161, Int.negSucc 20326928699271, Int.negSucc 2153503411253,
    Int.ofNat 14429493366477, Int.negSucc 3798303747696, Int.negSucc 8425428559711, Int.ofNat 5540939027492, Int.ofNat 3379830515835, Int.negSucc 4206778908258, Int.negSucc 231880348027, Int.ofNat 1872688703086,
    Int.negSucc 810591095694, Int.negSucc 133774761676, Int.ofNat 449492627432, Int.negSucc 350733776503, Int.ofNat 49702773419, Int.ofNat 110088045166, Int.negSucc 84984670719, Int.ofNat 33909318055,
    Int.negSucc 6801038176, Int.negSucc 6083964578, Int.ofNat 6406408767, Int.negSucc 3020924254, Int.ofNat 1415484152, Int.negSucc 447243724, Int.ofNat 95504477, Int.negSucc 26226977,
    Int.negSucc 5616, Int.ofNat 864806, Int.negSucc 219141, Int.ofNat 240434, Int.negSucc 1741, Int.ofNat 16709, Int.ofNat 591, Int.ofNat 617,
    Int.ofNat 30, Int.ofNat 13, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23146773030800508242, Int.negSucc 65416202270928578449, Int.ofNat 96666515840674176751, Int.negSucc 92786527016891615791, Int.ofNat 40623634746396094817, Int.ofNat 24634793275463617202, Int.negSucc 58029542216656194554, Int.ofNat 47267031210002464994,
    Int.negSucc 15156133477068096564, Int.negSucc 9733133615567277432, Int.ofNat 16709701978188550768, Int.negSucc 12126704047636946615, Int.ofNat 5722077956374126562, Int.negSucc 1959465108752785297, Int.ofNat 570094235220114905, Int.negSucc 169995911749098147,
    Int.ofNat 35397102445351939, Int.ofNat 8242235151363584, Int.negSucc 6975065621018138, Int.negSucc 1675454985212101, Int.ofNat 2796997889785735, Int.negSucc 52373728161480, Int.negSucc 1149978740855601, Int.ofNat 320626561309764,
    Int.ofNat 461518800896156, Int.negSucc 267154434637000, Int.negSucc 171933549718640, Int.ofNat 172880853917204, Int.ofNat 48090351966126, Int.negSucc 97859370138429, Int.ofNat 4489552423627, Int.ofNat 52636213049291,
    Int.negSucc 22096017975419, Int.negSucc 30888637898114, Int.ofNat 24766822068825, Int.ofNat 21000632631087, Int.negSucc 23995462429202, Int.negSucc 14035408395023, Int.ofNat 21550413810318, Int.ofNat 6917824019333,
    Int.negSucc 16090997019360, Int.negSucc 890336148358, Int.ofNat 8948460972098, Int.negSucc 2329730375578, Int.negSucc 2960522961996, Int.ofNat 2701858243963, Int.negSucc 371889018260, Int.negSucc 1451378384545,
    Int.ofNat 1202526718612, Int.ofNat 124917219239, Int.negSucc 615315605259, Int.ofNat 296540842812, Int.negSucc 8427402627, Int.negSucc 83400981453, Int.ofNat 85663099699, Int.negSucc 40086154647,
    Int.ofNat 2427525148, Int.ofNat 6222271316, Int.negSucc 5433314954, Int.ofNat 3498268292, Int.negSucc 1256150598, Int.ofNat 410357008, Int.negSucc 120394952, Int.ofNat 12462466,
    Int.negSucc 2303969, Int.negSucc 671269, Int.ofNat 625221, Int.negSucc 36071, Int.ofNat 67139, Int.ofNat 1408, Int.ofNat 3269, Int.ofNat 146,
    Int.ofNat 91, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 47081309403092175051, Int.ofNat 97210999430302182868, Int.negSucc 92786527016891615791, Int.ofNat 59849078700783461579, Int.negSucc 2577266756872759016, Int.negSucc 47139501432323715728, Int.ofNat 60581664368167731869, Int.negSucc 38715844175378275902,
    Int.ofNat 6326199109208942688, Int.ofNat 13806311530170886670, Int.negSucc 16780667113169656774, Int.ofNat 10820649706738184131, Int.negSucc 4683250521013507483, Int.ofNat 1490394614935345290, Int.negSucc 423200121697395166, Int.ofNat 129469674551826227,
    Int.negSucc 22554760003412500, Int.negSucc 11005056205631830, Int.ofNat 6196036339429438, Int.ofNat 2307698476200665, Int.negSucc 2679452421549223, Int.negSucc 182261620349039, Int.ofNat 1167494082252007, Int.negSucc 234954662578313,
    Int.negSucc 488528769432861, Int.ofNat 233518069458279, Int.ofNat 190979213119192, Int.negSucc 159894754093363, Int.negSucc 62213856603274, Int.ofNat 96757370726472, Int.ofNat 3954354056380, Int.negSucc 55682858207732,
    Int.ofNat 20539192557759, Int.ofNat 33425999192244, Int.negSucc 26216628732920, Int.negSucc 22059540630111, Int.ofNat 23747366122765, Int.ofNat 13130516600351, Int.negSucc 19224126993252, Int.negSucc 4083832171749,
    Int.ofNat 14039085358092, Int.negSucc 2576866772503, Int.negSucc 8493971141960, Int.ofNat 4987032797999, Int.ofNat 3608539089451, Int.negSucc 4091728510759, Int.negSucc 412455853614, Int.ofNat 1939685117421,
    Int.negSucc 744912112203, Int.negSucc 207972407548, Int.ofNat 456357572375, Int.negSucc 326934239145, Int.ofNat 35089626332, Int.ofNat 113638630159, Int.negSucc 83380417874, Int.ofNat 30882569890,
    Int.negSucc 5147165820, Int.negSucc 6359783529, Int.ofNat 6312477628, Int.negSucc 2879325462, Int.ofNat 1312553776, Int.negSucc 410005834, Int.ofNat 82669169, Int.negSucc 22478057,
    Int.negSucc 416046, Int.ofNat 954935, Int.negSucc 199892, Int.ofNat 223774, Int.negSucc 639, Int.ofNat 14858, Int.ofNat 555, Int.ofNat 527,
    Int.ofNat 26, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33422971132873670264, Int.negSucc 61287926903050375513, Int.ofNat 40623634746396094817, Int.negSucc 2577266756872759016, Int.negSucc 39617800353434288163, Int.ofNat 62530151950487911733, Int.negSucc 53817713588183474641, Int.ofNat 24014688956162983916,
    Int.ofNat 4539674912512839400, Int.negSucc 17435422356360143919, Int.ofNat 15814003431158740007, Int.negSucc 8827408613412542263, Int.ofNat 3389514183423416851, Int.negSucc 976376555064451685, Int.ofNat 278467462280789391, Int.negSucc 89866839410301614,
    Int.ofNat 9058090428328553, Int.ofNat 13315905094218044, Int.negSucc 4756273174046055, Int.negSucc 3076847947471889, Int.ofNat 2423503875303279, Int.ofNat 497190058095838, Int.negSucc 1157164155705047, Int.ofNat 104623580655216,
    Int.ofNat 520077892400730, Int.negSucc 185613476730754, Int.negSucc 217327337051522, Int.ofNat 144748290614708, Int.ofNat 75588793911109, Int.negSucc 91014382828810, Int.negSucc 10754470469793, Int.ofNat 54241197420392,
    Int.negSucc 13742062594171, Int.negSucc 35139167106358, Int.ofNat 19871039143323, Int.ofNat 25283260761574, Int.negSucc 21062957659997, Int.negSucc 17519583512538, Int.ofNat 20191386275679, Int.ofNat 9476532661744,
    Int.negSucc 15977974614416, Int.negSucc 2539096380069, Int.ofNat 9488739512849, Int.negSucc 1485369196642, Int.negSucc 3579529414866, Int.ofNat 2433791914426, Int.ofNat 21464044446, Int.negSucc 1472598996795,
    Int.ofNat 1068298123301, Int.ofNat 198464342784, Int.negSucc 622453315155, Int.ofNat 271760375398, Int.ofNat 16990262909, Int.negSucc 90106833012, Int.ofNat 81065540795, Int.negSucc 35818886354,
    Int.ofNat 432399072, Int.ofNat 6825410445, Int.negSucc 5253291261, Int.ofNat 3244034876, Int.negSucc 1132684617, Int.ofNat 349870880, Int.negSucc 101643608, Int.ofNat 8506027,
    Int.negSucc 1205547, Int.negSucc 661293, Int.ofNat 591986, Int.negSucc 27150, Int.ofNat 57922, Int.ofNat 1460, Int.ofNat 2655, Int.ofNat 123,
    Int.ofNat 69, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 884845441761292789, Int.negSucc 7678230647102799979, Int.ofNat 24634793275463617202, Int.negSucc 47139501432323715728, Int.ofNat 62530151950487911733, Int.negSucc 58499432020123064910, Int.ofNat 34904689038617779991, Int.negSucc 5368765032123239307,
    Int.negSucc 14398856547052621229, Int.ofNat 18817124205124620273, Int.negSucc 13337461615990616111, Int.ofNat 6302653616652612074, Int.negSucc 2066239834897477291, Int.ofNat 533149469968382994, Int.negSucc 169911631510495145, Int.ofNat 57627175391170004,
    Int.ofNat 3240926122717414, Int.negSucc 14255494700308208, Int.ofNat 2553202330165008, Int.ofNat 3819230486589999, Int.negSucc 1964644820435677, Int.negSucc 864293626255387, Int.ofNat 1096118359080985, Int.ofNat 56739606657474,
    Int.negSucc 536901612330523, Int.ofNat 115533232745919, Int.ofNat 241804100403110, Int.negSucc 116499771728528, Int.negSucc 95894238523776, Int.ofNat 84847954949796, Int.ofNat 23321764756274, Int.negSucc 56068353965716,
    Int.ofNat 9366646991915, Int.ofNat 37500314554364, Int.negSucc 19108107807281, Int.negSucc 26737711693348, Int.ofNat 18991494536752, Int.ofNat 17590445674478, Int.negSucc 16382430553854, Int.negSucc 7793510211759,
    Int.ofNat 12837522453911, Int.negSucc 92309296672, Int.negSucc 8393616172110, Int.ofNat 3771379874491, Int.ofNat 3964826463184, Int.negSucc 3771640203264, Int.negSucc 752142019807, Int.ofNat 2028777379451,
    Int.negSucc 605656833904, Int.negSucc 345992933136, Int.ofNat 462221254984, Int.negSucc 276781801649, Int.ofNat 7253687223, Int.ofNat 118474500189, Int.negSucc 79359088492, Int.ofNat 25018341401,
    Int.negSucc 2101144620, Int.negSucc 6758779342, Int.ofNat 6065486210, Int.negSucc 2599962299, Int.ofNat 1119609510, Int.negSucc 342396587, Int.ofNat 60645630, Int.negSucc 16101037,
    Int.negSucc 989003, Int.ofNat 1065552, Int.negSucc 161460, Int.ofNat 191890, Int.ofNat 1043, Int.ofNat 11654, Int.ofNat 478, Int.ofNat 382,
    Int.ofNat 19, Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25407507868124471950, Int.ofNat 53037585056654782605, Int.negSucc 58029542216656194554, Int.ofNat 60581664368167731869, Int.negSucc 53817713588183474641, Int.ofNat 34904689038617779991, Int.negSucc 9542157764850286638, Int.negSucc 11202129319315874098,
    Int.ofNat 19655855685792751638, Int.negSucc 16845758505770141076, Int.ofNat 9556768136922735907, Int.negSucc 3704125985642933708, Int.ofNat 985554122304988068, Int.negSucc 247019553761766245, Int.ofNat 108638071360356180, Int.negSucc 32149320199230760,
    Int.negSucc 13405243975258388, Int.ofNat 13113633390526160, Int.ofNat 264483822314557, Int.negSucc 4265755092366807, Int.ofNat 1252622847091932, Int.ofNat 1225943196075996, Int.negSucc 947838420952124, Int.negSucc 250380760955981,
    Int.ofNat 532326564502489, Int.negSucc 29872334184027, Int.negSucc 261949068681223, Int.ofNat 82211561183803, Int.ofNat 111543745103667, Int.negSucc 70459899504663, Int.negSucc 34240521955712, Int.ofNat 51990371974528,
    Int.ofNat 878041862090, Int.negSucc 39453523894115, Int.ofNat 10424270577483, Int.ofNat 30726061096436, Int.negSucc 14906269136687, Int.negSucc 22299843659917, Int.ofNat 16851392080121, Int.ofNat 13222680483252,
    Int.negSucc 15015324500031, Int.negSucc 5128259627145, Int.ofNat 9948702509416, Int.negSucc 48340983236, Int.negSucc 4436690787338, Int.ofNat 1909684305204, Int.ofNat 651944216481, Int.negSucc 1457015466380,
    Int.ofNat 820926215740, Int.ofNat 307431494712, Int.negSucc 615532202007, Int.ofNat 227155711892, Int.ofNat 54995676547, Int.negSucc 98277849589, Int.ofNat 72412192759, Int.negSucc 28795436911,
    Int.negSucc 2404843851, Int.ofNat 7541781570, Int.negSucc 4894772550, Int.ofNat 2824892783, Int.negSucc 944554141, Int.ofNat 263070562, Int.negSucc 75329451, Int.ofNat 3614389,
    Int.ofNat 135592, Int.negSucc 597636, Int.ofNat 525800, Int.negSucc 15023, Int.ofNat 44669, Int.ofNat 1420, Int.ofNat 1849, Int.ofNat 91,
    Int.ofNat 43, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25952183086505047090, Int.negSucc 50965389529546303899, Int.ofNat 47267031210002464994, Int.negSucc 38715844175378275902, Int.ofNat 24014688956162983916, Int.negSucc 5368765032123239307, Int.negSucc 11202129319315874098, Int.ofNat 19658103639856507787,
    Int.negSucc 18631578436893321463, Int.ofNat 12084399172544609786, Int.negSucc 5452482103914291690, Int.ofNat 1627445972315658707, Int.negSucc 337686618956893559, Int.ofNat 128418984917014431, Int.negSucc 77824388555122795, Int.ofNat 8809849256924176,
    Int.ofNat 20214533718876259, Int.negSucc 9430884889400110, Int.negSucc 3239927164132647, Int.ofNat 4131274389151275, Int.negSucc 317135333902836, Int.negSucc 1492996845696547, Int.ofNat 693484552617719, Int.ofNat 442869602863025,
    Int.negSucc 481774505637534, Int.negSucc 75092919218171, Int.ofNat 267669614718763, Int.negSucc 33501368665219, Int.negSucc 128609551528448, Int.ofNat 54685692799580, Int.ofNat 47811819052113, Int.negSucc 49271212581625,
    Int.negSucc 7779083483455, Int.ofNat 39235992502617, Int.negSucc 6723475161890, Int.negSucc 31080089930063, Int.ofNat 10153843744027, Int.ofNat 22740336682609, Int.negSucc 10773610952301, Int.negSucc 12696081993321,
    Int.ofNat 10084881437351, Int.ofNat 3560962948612, Int.negSucc 7667913508694, Int.ofNat 1764115693549, Int.ofNat 4231829911608, Int.negSucc 3093155536089, Int.negSucc 1191276772623, Int.ofNat 2050349549570,
    Int.negSucc 385100963768, Int.negSucc 521885800616, Int.ofNat 452588161045, Int.negSucc 197896168878, Int.negSucc 30296339100, Int.ofNat 120446181269, Int.negSucc 71638820417, Int.ofNat 16856482861,
    Int.ofNat 1792128788, Int.negSucc 7020877100, Int.ofNat 5577532197, Int.negSucc 2198245173, Int.ofNat 863427288, Int.negSucc 256899077, Int.ofNat 35536968, Int.negSucc 8913890,
    Int.negSucc 1383881, Int.ofNat 1101572, Int.negSucc 108495, Int.ofNat 148804, Int.ofNat 2494, Int.ofNat 7930, Int.ofNat 364, Int.ofNat 229,
    Int.ofNat 12, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 11183717006776697035, Int.ofNat 20576240315601378295, Int.negSucc 15156133477068096564, Int.ofNat 6326199109208942688, Int.ofNat 4539674912512839400, Int.negSucc 14398856547052621229, Int.ofNat 19655855685792751638, Int.negSucc 18631578436893321463,
    Int.ofNat 13028864276894840887, Int.negSucc 6595350246786451253, Int.ofNat 2236900896762470153, Int.negSucc 449256131579134898, Int.ofNat 111121712989112240, Int.negSucc 107093737391581987, Int.ofNat 48833503530311053, Int.ofNat 13602176861968798,
    Int.negSucc 21385565164275263, Int.ofNat 3455914203404845, Int.ofNat 5538656875084541, Int.negSucc 3188937049650561, Int.negSucc 715872085104805, Int.ofNat 1562816491582848, Int.negSucc 331880914592260, Int.negSucc 608068300424971,
    Int.ofNat 381254162228807, Int.ofNat 179972019515735, Int.negSucc 250751343532352, Int.negSucc 20527481917325, Int.ofNat 133590510469867, Int.negSucc 27875430743838, Int.negSucc 58497133211326, Int.ofNat 39437587531013,
    Int.ofNat 20238992974268, Int.negSucc 39229606977419, Int.negSucc 4052569923362, Int.ofNat 34101524877620, Int.negSucc 4441186184223, Int.negSucc 26259091845709, Int.ofNat 10323630745081, Int.ofNat 16966512450626,
    Int.negSucc 12170341635192, Int.negSucc 8159224617933, Int.ofNat 9649227966905, Int.ofNat 1888826550301, Int.negSucc 5209438482962, Int.ofNat 1066089932102, Int.ofNat 1434651512124, Int.negSucc 1336946728891,
    Int.ofNat 445808560505, Int.ofNat 427101369685, Int.negSucc 570173653563, Int.ofNat 160877447166, Int.ofNat 97849454452, Int.negSucc 103738177310, Int.ofNat 58983898521, Int.negSucc 19449679739,
    Int.negSucc 5389513846, Int.ofNat 8006655673, Int.negSucc 4312730766, Int.ofNat 2265592200, Int.negSucc 718063763, Int.ofNat 168066754, Int.negSucc 47331123, Int.negSucc 487927,
    Int.ofNat 1231033, Int.negSucc 460287, Int.ofNat 424749, Int.negSucc 3427, Int.ofNat 30168, Int.ofNat 1203, Int.ofNat 1079, Int.ofNat 56,
    Int.ofNat 21, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2817778288763799758, Int.ofNat 6725014762336076152, Int.negSucc 9733133615567277432, Int.ofNat 13806311530170886670, Int.negSucc 17435422356360143919, Int.ofNat 18817124205124620273, Int.negSucc 16845758505770141076, Int.ofNat 12084399172544609786,
    Int.negSucc 6595350246786451253, Int.ofNat 2491542834649169133, Int.negSucc 535606811748438606, Int.ofNat 81424747753216589, Int.negSucc 109578356165191619, Int.ofNat 90087779096213700, Int.negSucc 8855294695950917, Int.negSucc 28640320713521859,
    Int.ofNat 15141402389594283, Int.ofNat 3239337246769209, Int.negSucc 6193194387712828, Int.ofNat 1497788511176814, Int.ofNat 1583566082590526, Int.negSucc 1346714495025101, Int.negSucc 95928099021488, Int.ofNat 690916586105136,
    Int.negSucc 219094398990632, Int.negSucc 277334681061742, Int.ofNat 205977460431667, Int.ofNat 80377699187289, Int.negSucc 130708965478880, Int.ofNat 1695997990974, Int.ofNat 65761957258740, Int.negSucc 28952212275665,
    Int.negSucc 27445882110563, Int.ofNat 33347128769858, Int.ofNat 10530908804001, Int.negSucc 31168916503974, Int.negSucc 3259626638934, Int.ofNat 25932729532189, Int.negSucc 1673483732020, Int.negSucc 17310230173890,
    Int.ofNat 5059734023639, Int.ofNat 7818439944143, Int.negSucc 5753999000459, Int.negSucc 1000287366891, Int.ofNat 4082241435572, Int.negSucc 1911983981406, Int.negSucc 1609196191926, Int.ofNat 1882035855677,
    Int.negSucc 91092947338, Int.negSucc 687760447811, Int.ofNat 409992333442, Int.negSucc 93108230366, Int.negSucc 71006435174, Int.ofNat 114579682261, Int.negSucc 59151635591, Int.ofNat 7493077426,
    Int.ofNat 5714462418, Int.negSucc 6869749650, Int.ofNat 4785661373, Int.negSucc 1710832698, Int.ofNat 583757228, Int.negSucc 168934141, Int.ofNat 13787977, Int.negSucc 2747267,
    Int.negSucc 1380426, Int.ofNat 1002337, Int.negSucc 53118, Int.ofNat 101690, Int.ofNat 3039, Int.ofNat 4558, Int.ofNat 233, Int.ofNat 110,
    Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8050181750766766129, Int.negSucc 16301953026755722937, Int.ofNat 16709701978188550768, Int.negSucc 16780667113169656774, Int.ofNat 15814003431158740007, Int.negSucc 13337461615990616111, Int.ofNat 9556768136922735907, Int.negSucc 5452482103914291690,
    Int.ofNat 2236900896762470153, Int.negSucc 535606811748438606, Int.ofNat 67794618556112864, Int.negSucc 100687395192841908, Int.ofNat 117618986496360073, Int.negSucc 37362387143646117, Int.negSucc 27491703490233235, Int.ofNat 28000195113295919,
    Int.negSucc 3453257561611537, Int.negSucc 7838872325757742, Int.ofNat 4667882507288343, Int.ofNat 494791594177344, Int.negSucc 1995898437895667, Int.ofNat 843033270891984, Int.ofNat 501695436779200, Int.negSucc 656263809108550,
    Int.ofNat 18159937041227, Int.ofNat 332997888907763, Int.negSucc 126927827292302, Int.negSucc 132756290554175, Int.ofNat 108299963656765, Int.ofNat 33098303898871, Int.negSucc 67691596291319, Int.ofNat 12377247068957,
    Int.ofNat 37760682643322, Int.negSucc 28872300364356, Int.negSucc 21130346613495, Int.ofNat 30555387192293, Int.ofNat 9834225324817, Int.negSucc 25873273300784, Int.ofNat 81877130483, Int.ofNat 18520331932701,
    Int.negSucc 6516390858634, Int.negSucc 10532970891516, Int.ofNat 7759500685969, Int.ofNat 3947574548540, Int.negSucc 5395921881386, Int.negSucc 72197593397, Int.ofNat 2176959741119, Int.negSucc 1046246107587,
    Int.negSucc 36028246399, Int.ofNat 519137441666, Int.negSucc 463136254423, Int.ofNat 75995311527, Int.ofNat 133795439330, Int.negSucc 101725098136, Int.ofNat 41136131049, Int.negSucc 8835227337,
    Int.negSucc 7697825340, Int.ofNat 7860002876, Int.negSucc 3512209170, Int.ofNat 1624623771, Int.negSucc 486778979, Int.ofNat 83972930, Int.negSucc 23207222, Int.negSucc 2654841,
    Int.ofNat 1758321, Int.negSucc 276506, Int.ofNat 301933, Int.ofNat 4116, Int.ofNat 17312, Int.ofNat 838, Int.ofNat 507, Int.ofNat 27,
    Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6514450327572784909, Int.ofNat 12818399528886261259, Int.negSucc 12126704047636946615, Int.ofNat 10820649706738184131, Int.negSucc 8827408613412542263, Int.ofNat 6302653616652612074, Int.negSucc 3704125985642933708, Int.ofNat 1627445972315658707,
    Int.negSucc 449256131579134898, Int.ofNat 81424747753216589, Int.negSucc 100687395192841908, Int.ofNat 126719627698895871, Int.negSucc 56807516124195126, Int.negSucc 21535828585781152, Int.ofNat 37832264059007679, Int.negSucc 12614690094440727,
    Int.negSucc 7258014759814255, Int.ofNat 8016478463769139, Int.negSucc 1563381098860002, Int.negSucc 2009464617867402, Int.ofNat 1757686920947847, Int.negSucc 157384078513259, Int.negSucc 777426771749003, Int.ofNat 480683760132104,
    Int.ofNat 193097975182831, Int.negSucc 335369786795154, Int.ofNat 26841237561691, Int.ofNat 167499103242500, Int.negSucc 71475181745649, Int.negSucc 58990746818709, Int.ofNat 58854938315435, Int.ofNat 5064651896799,
    Int.negSucc 40336365683473, Int.ofNat 15501362328398, Int.ofNat 28009640438310, Int.negSucc 22321895950170, Int.negSucc 18934254553678, Int.ofNat 23296959749937, Int.ofNat 10009043961002, Int.negSucc 19002093760843,
    Int.negSucc 2203591682415, Int.ofNat 11300364711120, Int.negSucc 2306250086159, Int.negSucc 4059687963950, Int.ofNat 3168656857859, Int.negSucc 229121398627, Int.negSucc 1820945868924, Int.ofNat 1411187347694,
    Int.ofNat 235028625422, Int.negSucc 774925347407, Int.ofNat 321363907415, Int.ofNat 23937199781, Int.negSucc 105183437032, Int.ofNat 97096793906, Int.negSucc 41949807666, Int.negSucc 1385823735,
    Int.ofNat 8695753528, Int.negSucc 6135431024, Int.ofNat 3710596010, Int.negSucc 1198047920, Int.ofNat 326982088, Int.negSucc 92938771, Int.negSucc 184244, Int.ofNat 1215517,
    Int.negSucc 1008811, Int.ofNat 778277, Int.negSucc 10599, Int.ofNat 59209, Int.ofNat 2557, Int.ofNat 2122, Int.ofNat 118, Int.ofNat 39,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3300013646260953935, Int.negSucc 6377790344160867703, Int.ofNat 5722077956374126562, Int.negSucc 4683250521013507483, Int.ofNat 3389514183423416851, Int.negSucc 2066239834897477291, Int.ofNat 985554122304988068, Int.negSucc 337686618956893559,
    Int.ofNat 111121712989112240, Int.negSucc 109578356165191619, Int.ofNat 117618986496360073, Int.negSucc 56807516124195126, Int.negSucc 18281848431260531, Int.ofNat 42717426857525488, Int.negSucc 20482237532751472, Int.negSucc 5066009353840166,
    Int.ofNat 10730670822157746, Int.negSucc 4154109368669696, Int.negSucc 1459082709267320, Int.ofNat 2417515184592414, Int.negSucc 977254141250888, Int.negSucc 484883425282556, Int.ofNat 820729356101882, Int.negSucc 192099799706367,
    Int.negSucc 355864605300432, Int.ofNat 259844924354461, Int.ofNat 85824395415936, Int.negSucc 172811128049758, Int.ofNat 19321808275576, Int.ofNat 82533866680662, Int.negSucc 44204616762299, Int.negSucc 22819667253236,
    Int.ofNat 41348301854184, Int.negSucc 6090298323761, Int.negSucc 33367283115385, Int.ofNat 15801591623382, Int.ofNat 23773320122072, Int.negSucc 17268508877500, Int.negSucc 12162585727900, Int.ofNat 15075742392250,
    Int.ofNat 1816785221155, Int.negSucc 10560513390081, Int.ofNat 3736629747260, Int.ofNat 5348132138871, Int.negSucc 4438280240055, Int.negSucc 1291878259944, Int.ofNat 2569207484805, Int.negSucc 565060587633,
    Int.negSucc 537012405693, Int.ofNat 538518831501, Int.negSucc 287386494042, Int.negSucc 16005096098, Int.ofNat 149271507318, Int.negSucc 88601137324, Int.ofNat 21074857085, Int.ofNat 1293884901,
    Int.negSucc 8630783915, Int.ofNat 6897954934, Int.negSucc 2575808926, Int.ofNat 993780498, Int.negSucc 284175635, Int.ofNat 24975723, Int.negSucc 6502429, Int.negSucc 2798813,
    Int.ofNat 1683171, Int.negSucc 107577, Int.ofNat 182089, Int.ofNat 6276, Int.ofNat 8078, Int.ofNat 449, Int.ofNat 180, Int.ofNat 9,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1198923006905187267, Int.ofNat 2283007495112885545, Int.negSucc 1959465108752785297, Int.ofNat 1490394614935345290, Int.negSucc 976376555064451685, Int.ofNat 533149469968382994, Int.negSucc 247019553761766245, Int.ofNat 128418984917014431,
    Int.negSucc 107093737391581987, Int.ofNat 90087779096213700, Int.negSucc 37362387143646117, Int.negSucc 21535828585781152, Int.ofNat 42717426857525488, Int.negSucc 23566956987157405, Int.negSucc 3124966979305738, Int.ofNat 12355636589486647,
    Int.negSucc 6574089770936402, Int.negSucc 588053440766201, Int.ofNat 2817701936648072, Int.negSucc 1705151838067550, Int.ofNat 16247755022864, Int.ofNat 870035062831181, Int.negSucc 617726612343809, Int.negSucc 133191350164755,
    Int.ofNat 419070337213246, Int.negSucc 123359066451297, Int.negSucc 172846171240256, Int.ofNat 137942397846784, Int.ofNat 37958387424530, Int.negSucc 85277543386106, Int.ofNat 16713524741875, Int.ofNat 38181910716083,
    Int.negSucc 34062852334920, Int.negSucc 11667941296899, Int.ofNat 35736189831420, Int.negSucc 2730831983042, Int.negSucc 29957621387306, Int.ofNat 11642071366162, Int.ofNat 20223018046187, Int.negSucc 14700748853442,
    Int.negSucc 9894468417114, Int.ofNat 11862270426078, Int.ofNat 2239077207826, Int.negSucc 6341058192969, Int.ofNat 1357744930909, Int.ofNat 1639541994668, Int.negSucc 1631341258756, Int.ofNat 618109928843,
    Int.ofNat 510923480206, Int.negSucc 713792471085, Int.ofNat 188278164791, Int.ofNat 126680258924, Int.negSucc 121936369623, Int.ofNat 68071137250, Int.negSucc 21973136060, Int.negSucc 7867054499,
    Int.ofNat 9896625678, Int.negSucc 4860699447, Int.ofNat 2489042679, Int.negSucc 731953013, Int.ofNat 133221133, Int.negSucc 38314533, Int.negSucc 5559960, Int.ofNat 2774679,
    Int.negSucc 504204, Int.ofNat 501154, Int.ofNat 10101, Int.ofNat 28043, Int.ofNat 1528, Int.ofNat 749, Int.ofNat 42, Int.ofNat 9,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 359413005807358318, Int.negSucc 678838578412207616, Int.ofNat 570094235220114905, Int.negSucc 423200121697395166, Int.ofNat 278467462280789391, Int.negSucc 169911631510495145, Int.ofNat 108638071360356180, Int.negSucc 77824388555122795,
    Int.ofNat 48833503530311053, Int.negSucc 8855294695950917, Int.negSucc 27491703490233235, Int.ofNat 37832264059007679, Int.negSucc 20482237532751472, Int.negSucc 3124966979305738, Int.ofNat 12874456502703720, Int.negSucc 8055249106586742,
    Int.ofNat 213922672577306, Int.ofNat 3027848995953725, Int.negSucc 2265875996207183, Int.ofNat 500730744533062, Int.ofNat 696617344333286, Int.negSucc 877343747938116, Int.ofNat 227913748422465, Int.ofNat 393915867434577,
    Int.negSucc 350538784955643, Int.negSucc 47951660041359, Int.ofNat 216475127564977, Int.negSucc 71312636840786, Int.negSucc 84316021582551, Int.ofNat 73010307547058, Int.ofNat 9294480015316, Int.negSucc 44112986672538,
    Int.ofNat 21096799473910, Int.ofNat 21406294044796, Int.negSucc 29950153083616, Int.negSucc 8598966829287, Int.ofNat 28963535220396, Int.ofNat 362526599132, Int.negSucc 21174603171449, Int.ofNat 5036580237816,
    Int.ofNat 10449766486999, Int.negSucc 6713291606563, Int.negSucc 1897733872921, Int.ofNat 5081682845849, Int.negSucc 2080375639162, Int.negSucc 2155392048070, Int.ofNat 2280541900985, Int.ofNat 27480723142,
    Int.negSucc 897735972340, Int.ofNat 452919053941, Int.negSucc 68863584239, Int.negSucc 95079389184, Int.ofNat 134619226899, Int.negSucc 64081853620, Int.ofNat 2793440553, Int.ofNat 8826737675,
    Int.negSucc 7932880064, Int.ofNat 5208506180, Int.negSucc 1650400243, Int.ofNat 474701174, Int.negSucc 133887298, Int.negSucc 4600575, Int.ofNat 2113050, Int.negSucc 1755562,
    Int.ofNat 1221361, Int.negSucc 4716, Int.ofNat 88900, Int.ofNat 4613, Int.ofNat 2860, Int.ofNat 169, Int.ofNat 43, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 106131424209423653, Int.ofNat 200762625588461289, Int.negSucc 169995911749098147, Int.ofNat 129469674551826227, Int.negSucc 89866839410301614, Int.ofNat 57627175391170004, Int.negSucc 32149320199230760, Int.ofNat 8809849256924176,
    Int.ofNat 13602176861968798, Int.negSucc 28640320713521859, Int.ofNat 28000195113295919, Int.negSucc 12614690094440727, Int.negSucc 5066009353840166, Int.ofNat 12355636589486647, Int.negSucc 8055249106586742, Int.ofNat 539138348035328,
    Int.ofNat 3123621068786506, Int.negSucc 2630240579765193, Int.ofNat 852165518876445, Int.ofNat 477737991804375, Int.negSucc 948404389706960, Int.ofNat 557565998890633, Int.ofNat 191256779256995, Int.negSucc 485292892220995,
    Int.ofNat 161314279518950, Int.ofNat 194168724560249, Int.negSucc 185425158747640, Int.negSucc 18023383192674, Int.ofNat 110119859618453, Int.negSucc 40086266752652, Int.negSucc 37944012560602, Int.ofNat 43511990471577,
    Int.negSucc 5398167021086, Int.negSucc 33324224200092, Int.ofNat 23381082412679, Int.ofNat 20834643338562, Int.negSucc 26472596165143, Int.negSucc 7329116133455, Int.ofNat 21945037807807, Int.negSucc 3348411027332,
    Int.negSucc 14006923562648, Int.ofNat 7646050790983, Int.ofNat 6170735358631, Int.negSucc 6400522954071, Int.negSucc 944960717156, Int.ofNat 2996271896047, Int.negSucc 966988676212, Int.negSucc 328611139806,
    Int.ofNat 635009660022, Int.negSucc 476971788770, Int.ofNat 34838600715, Int.ofNat 182538285512, Int.negSucc 113590879279, Int.ofNat 33249231422, Int.negSucc 3070908687, Int.negSucc 10597390656,
    Int.ofNat 8992067804, Int.negSucc 3317634228, Int.ofNat 1346400091, Int.negSucc 372102484, Int.ofNat 21384058, Int.negSucc 7101339, Int.negSucc 4917538, Int.ofNat 2576526,
    Int.negSucc 121207, Int.ofNat 257239, Int.ofNat 12080, Int.ofNat 10064, Int.ofNat 613, Int.ofNat 177, Int.ofNat 9, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 24160511249085607, Int.negSucc 44834528365970216, Int.ofNat 35397102445351939, Int.negSucc 22554760003412500, Int.ofNat 9058090428328553, Int.ofNat 3240926122717414, Int.negSucc 13405243975258388, Int.ofNat 20214533718876259,
    Int.negSucc 21385565164275263, Int.ofNat 15141402389594283, Int.negSucc 3453257561611537, Int.negSucc 7258014759814255, Int.ofNat 10730670822157746, Int.negSucc 6574089770936402, Int.ofNat 213922672577306, Int.ofNat 3123621068786506,
    Int.negSucc 2757370072235682, Int.ofNat 1023623510738965, Int.ofNat 324106146767456, Int.negSucc 920771814874890, Int.ofNat 756488349647980, Int.negSucc 63300055821005, Int.negSucc 483126404608191, Int.ofNat 374388150214112,
    Int.ofNat 74124725532635, Int.negSucc 255995323001314, Int.ofNat 94056603861367, Int.ofNat 92879040029265, Int.negSucc 96135423489682, Int.negSucc 3574453924867, Int.ofNat 51093608627431, Int.negSucc 28364996895353,
    Int.negSucc 14920176153434, Int.ofNat 34487771060145, Int.negSucc 6056535051856, Int.negSucc 29964829076925, Int.ofNat 17228635440388, Int.ofNat 19991297128706, Int.negSucc 19603272208506, Int.negSucc 8791097212358,
    Int.ofNat 14572689668867, Int.ofNat 668778730489, Int.negSucc 6914367353297, Int.ofNat 2599463284528, Int.ofNat 1123077150650, Int.negSucc 2162734701089, Int.ofNat 1196340911032, Int.ofNat 538756787898,
    Int.negSucc 944098675142, Int.ofNat 269193219460, Int.ofNat 128989438045, Int.negSucc 138735118594, Int.ofNat 91555076681, Int.negSucc 32802616660, Int.negSucc 9386176691, Int.ofNat 12116640355,
    Int.negSucc 5982945306, Int.ofNat 3196488361, Int.negSucc 888624792, Int.ofNat 137832691, Int.negSucc 42637011, Int.negSucc 11068181, Int.ofNat 4454469, Int.negSucc 613578,
    Int.ofNat 677778, Int.ofNat 26041, Int.ofNat 32724, Int.ofNat 2046, Int.ofNat 679, Int.ofNat 37, Int.ofNat 5, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2587807861677960, Int.negSucc 6020095256647115, Int.ofNat 8242235151363584, Int.negSucc 11005056205631830, Int.ofNat 13315905094218044, Int.negSucc 14255494700308208, Int.ofNat 13113633390526160, Int.negSucc 9430884889400110,
    Int.ofNat 3455914203404845, Int.ofNat 3239337246769209, Int.negSucc 7838872325757742, Int.ofNat 8016478463769139, Int.negSucc 4154109368669696, Int.negSucc 588053440766201, Int.ofNat 3027848995953725, Int.negSucc 2630240579765193,
    Int.ofNat 1023623510738965, Int.ofNat 269972332237761, Int.negSucc 876185881669204, Int.ofNat 841849320545868, Int.negSucc 262426982463852, Int.negSucc 386902385304544, Int.ofNat 509575474555262, Int.negSucc 97639932123029,
    Int.negSucc 258941369291334, Int.ofNat 206925126690638, Int.ofNat 29266756963485, Int.negSucc 130729769771074, Int.ofNat 55003577358948, Int.ofNat 41143544070582, Int.negSucc 51165635478195, Int.ofNat 9440359616936,
    Int.ofNat 26028216956662, Int.negSucc 29026701241751, Int.negSucc 6949552945941, Int.ofNat 31479292706446, Int.negSucc 4269873407084, Int.negSucc 23256427549193, Int.ofNat 9826134927359, Int.ofNat 10672496409538,
    Int.negSucc 10222973185508, Int.negSucc 739142193276, Int.ofNat 6906234236360, Int.negSucc 3409845929346, Int.negSucc 2676669075562, Int.ofNat 3022321233072, Int.negSucc 27339462651, Int.negSucc 1057271424461,
    Int.ofNat 545155137209, Int.negSucc 126575670178, Int.negSucc 95698467461, Int.ofNat 170794172143, Int.negSucc 80996263299, Int.ofNat 2776400216, Int.ofNat 10238500798, Int.negSucc 9607359708,
    Int.ofNat 6443452949, Int.negSucc 1887649522, Int.ofNat 502633010, Int.negSucc 142682069, Int.negSucc 18322840, Int.ofNat 5250524, Int.negSucc 2219576, Int.ofNat 1617366,
    Int.ofNat 38698, Int.ofNat 98457, Int.ofNat 6263, Int.ofNat 2411, Int.ofNat 141, Int.ofNat 21, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3690287129079975, Int.ofNat 7298001910160069, Int.negSucc 6975065621018138, Int.ofNat 6196036339429438, Int.negSucc 4756273174046055, Int.ofNat 2553202330165008, Int.ofNat 264483822314557, Int.negSucc 3239927164132647,
    Int.ofNat 5538656875084541, Int.negSucc 6193194387712828, Int.ofNat 4667882507288343, Int.negSucc 1563381098860002, Int.negSucc 1459082709267320, Int.ofNat 2817701936648072, Int.negSucc 2265875996207183, Int.ofNat 852165518876445,
    Int.ofNat 324106146767456, Int.negSucc 876185881669204, Int.ofNat 864212191280669, Int.negSucc 371619115585891, Int.negSucc 287950600324870, Int.ofNat 561654314146850, Int.negSucc 259605418058838, Int.negSucc 193646038715981,
    Int.ofNat 289858308858983, Int.negSucc 60013797148036, Int.negSucc 126717751517445, Int.ofNat 109083704722705, Int.ofNat 8216231342752, Int.negSucc 65811578691468, Int.ofNat 33128470770365, Int.ofNat 13967115730213,
    Int.negSucc 35355802234613, Int.ofNat 17499222928500, Int.ofNat 24196461922242, Int.negSucc 28663270443766, Int.negSucc 8618788013663, Int.ofNat 26467841498586, Int.negSucc 4424543069073, Int.negSucc 17530452030788,
    Int.ofNat 9722743262671, Int.ofNat 7771133027362, Int.negSucc 7995366484563, Int.negSucc 1189126396929, Int.ofNat 3608232645221, Int.negSucc 1161876847322, Int.negSucc 311334636316, Int.ofNat 745829302742,
    Int.negSucc 614477262166, Int.ofNat 46856254574, Int.ofNat 230095184434, Int.negSucc 133834383873, Int.ofNat 36626189705, Int.negSucc 3538635723, Int.negSucc 13284767778, Int.ofNat 10943625565,
    Int.negSucc 3639461857, Int.ofNat 1424664870, Int.negSucc 377168814, Int.negSucc 12273231, Int.negSucc 722776, Int.negSucc 6580386, Int.ofNat 3458280, Int.negSucc 4203,
    Int.ofNat 274318, Int.ofNat 17558, Int.ofNat 7985, Int.ofNat 492, Int.ofNat 81, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 570891638463567, Int.ofNat 1279060211905521, Int.negSucc 1675454985212101, Int.ofNat 2307698476200665, Int.negSucc 3076847947471889, Int.ofNat 3819230486589999, Int.negSucc 4265755092366807, Int.ofNat 4131274389151275,
    Int.negSucc 3188937049650561, Int.ofNat 1497788511176814, Int.ofNat 494791594177344, Int.negSucc 2009464617867402, Int.ofNat 2417515184592414, Int.negSucc 1705151838067550, Int.ofNat 500730744533062, Int.ofNat 477737991804375,
    Int.negSucc 920771814874890, Int.ofNat 841849320545868, Int.negSucc 371619115585891, Int.negSucc 249673324133063, Int.ofNat 577519104295614, Int.negSucc 362606514790802, Int.negSucc 108397541423417, Int.ofNat 332375158508309,
    Int.negSucc 158717188115376, Int.negSucc 93009636780390, Int.ofNat 146334258258614, Int.negSucc 40773781197609, Int.negSucc 57429104835877, Int.ofNat 56606313370480, Int.negSucc 3298418825185, Int.negSucc 30324702127889,
    Int.ofNat 28015027255698, Int.ofNat 3456351934715, Int.negSucc 31388520025377, Int.ofNat 14602878453694, Int.ofNat 23295682564091, Int.negSucc 21215984062636, Int.negSucc 11015162007607, Int.ofNat 17202013178036,
    Int.ofNat 1162740090658, Int.negSucc 8517824521330, Int.ofNat 3066123054521, Int.ofNat 1447474636610, Int.negSucc 2665521532541, Int.ofNat 1454494320457, Int.ofNat 719154248243, Int.negSucc 1173368600319,
    Int.ofNat 283040244146, Int.ofNat 183675432654, Int.negSucc 160747097302, Int.ofNat 102510997532, Int.negSucc 35893888939, Int.negSucc 14174491004, Int.ofNat 15065921228, Int.negSucc 6450714134,
    Int.ofNat 3383787011, Int.negSucc 857451719, Int.ofNat 56686702, Int.negSucc 27834125, Int.negSucc 16614987, Int.ofNat 6484279, Int.negSucc 310362, Int.ofNat 707663,
    Int.ofNat 44818, Int.ofNat 24703, Int.ofNat 1608, Int.ofNat 288, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1425634427292942, Int.negSucc 2841760547254285, Int.ofNat 2796997889785735, Int.negSucc 2679452421549223, Int.ofNat 2423503875303279, Int.negSucc 1964644820435677, Int.ofNat 1252622847091932, Int.negSucc 317135333902836,
    Int.negSucc 715872085104805, Int.ofNat 1583566082590526, Int.negSucc 1995898437895667, Int.ofNat 1757686920947847, Int.negSucc 977254141250888, Int.ofNat 16247755022864, Int.ofNat 696617344333286, Int.negSucc 948404389706960,
    Int.ofNat 756488349647980, Int.negSucc 262426982463852, Int.negSucc 287950600324870, Int.ofNat 577519104295614, Int.negSucc 395237131449722, Int.negSucc 58936936741797, Int.ofNat 340606027063121, Int.negSucc 235214442504990,
    Int.negSucc 46904654077903, Int.ofNat 171825302096196, Int.negSucc 88545395514643, Int.negSucc 34305328566010, Int.ofNat 74295581228242, Int.negSucc 30346646477567, Int.negSucc 21927839045269, Int.ofNat 33159227844304,
    Int.negSucc 15298301384941, Int.negSucc 16702819445452, Int.ofNat 30425403212260, Int.ofNat 1022439533374, Int.negSucc 27523187675060, Int.ofNat 8848759150956, Int.ofNat 14784455551263, Int.negSucc 11597627931632,
    Int.negSucc 2494179644528, Int.ofNat 8653188547200, Int.negSucc 3487254960733, Int.negSucc 3721713540050, Int.ofNat 3611263872337, Int.ofNat 267208482341, Int.negSucc 1396756277506, Int.ofNat 569527896831,
    Int.negSucc 77313999114, Int.negSucc 125224551294, Int.ofNat 199252699088, Int.negSucc 87320443503, Int.negSucc 6008892644, Int.ofNat 14729975469, Int.negSucc 10567142583, Int.ofNat 6907979200,
    Int.negSucc 1741747823, Int.ofNat 315631434, Int.negSucc 105397534, Int.negSucc 35878860, Int.ofNat 10144718, Int.negSucc 1501896, Int.ofNat 1688027, Int.ofNat 102914,
    Int.ofNat 71564, Int.ofNat 4928, Int.ofNat 956, Int.ofNat 39, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 120837947706493, Int.ofNat 193640915902516, Int.negSucc 52373728161480, Int.negSucc 182261620349039, Int.ofNat 497190058095838, Int.negSucc 864293626255387, Int.ofNat 1225943196075996, Int.negSucc 1492996845696547,
    Int.ofNat 1562816491582848, Int.negSucc 1346714495025101, Int.ofNat 843033270891984, Int.negSucc 157384078513259, Int.negSucc 484883425282556, Int.ofNat 870035062831181, Int.negSucc 877343747938116, Int.ofNat 557565998890633,
    Int.negSucc 63300055821005, Int.negSucc 386902385304544, Int.ofNat 561654314146850, Int.negSucc 362606514790802, Int.negSucc 58936936741797, Int.ofNat 338196493316668, Int.negSucc 268649819389956, Int.negSucc 4590651179538,
    Int.ofNat 180482599052279, Int.negSucc 126322229929782, Int.negSucc 12227765327698, Int.ofNat 79849164537861, Int.negSucc 54601474772703, Int.negSucc 9754666128492, Int.ofNat 39038830722728, Int.negSucc 26047581056710,
    Int.negSucc 3148752300399, Int.ofNat 31167688054231, Int.negSucc 20961897096655, Int.negSucc 18510602053345, Int.ofNat 27643637907193, Int.ofNat 1653012275917, Int.negSucc 21776418366865, Int.ofNat 8341174616092,
    Int.ofNat 11288148330075, Int.negSucc 9002251504845, Int.negSucc 2826687463217, Int.ofNat 4749111303155, Int.negSucc 852375158727, Int.negSucc 771292412806, Int.ofNat 850597471934, Int.negSucc 611903801003,
    Int.negSucc 6439942572, Int.ofNat 296559799267, Int.negSucc 145585454186, Int.ofNat 22016255676, Int.ofNat 3356272203, Int.negSucc 15894585321, Int.ofNat 12168885573, Int.negSucc 3241479676,
    Int.ofNat 1029377095, Int.negSucc 283293722, Int.negSucc 64523743, Int.ofNat 11332739, Int.negSucc 5155999, Int.ofNat 3711594, Int.ofNat 207318, Int.ofNat 194500,
    Int.ofNat 14197, Int.ofNat 2977, Int.ofNat 127, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 562063784075466, Int.ofNat 1133584965027349, Int.negSucc 1149978740855601, Int.ofNat 1167494082252007, Int.negSucc 1157164155705047, Int.ofNat 1096118359080985, Int.negSucc 947838420952124, Int.ofNat 693484552617719,
    Int.negSucc 331880914592260, Int.negSucc 95928099021488, Int.ofNat 501695436779200, Int.negSucc 777426771749003, Int.ofNat 820729356101882, Int.negSucc 617726612343809, Int.ofNat 227913748422465, Int.ofNat 191256779256995,
    Int.negSucc 483126404608191, Int.ofNat 509575474555262, Int.negSucc 259605418058838, Int.negSucc 108397541423417, Int.ofNat 340606027063121, Int.negSucc 268649819389956, Int.ofNat 13400116407651, Int.ofNat 174862983029224,
    Int.negSucc 153419785484366, Int.ofNat 9948596017014, Int.ofNat 77977653863068, Int.negSucc 67262658134347, Int.ofNat 7092708228476, Int.ofNat 37461850605331, Int.negSucc 33332879495021, Int.ofNat 4580542570572,
    Int.ofNat 22249218969114, Int.negSucc 28038457043070, Int.negSucc 258246560066, Int.ofNat 30185760535683, Int.negSucc 15761079316323, Int.negSucc 19200461977563, Int.ofNat 18480545265570, Int.ofNat 6206369520566,
    Int.negSucc 11599478358020, Int.ofNat 1423638506733, Int.ofNat 3388426443267, Int.negSucc 2757514507624, Int.ofNat 976525735173, Int.ofNat 1061929043317, Int.negSucc 1323991911248, Int.ofNat 186596286094,
    Int.ofNat 320138826003, Int.negSucc 184858341985, Int.ofNat 83944410779, Int.negSucc 25991497342, Int.negSucc 21319039970, Int.ofNat 18221765672, Int.negSucc 5646490387, Int.ofNat 2654712326,
    Int.negSucc 632428091, Int.negSucc 87384664, Int.ofNat 1277564, Int.negSucc 14747968, Int.ofNat 7477317, Int.ofNat 344491, Int.ofNat 496753, Int.ofNat 38541,
    Int.ofNat 8721, Int.ofNat 382, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 194511802063533, Int.negSucc 375084883600205, Int.ofNat 320626561309764, Int.negSucc 234954662578313, Int.ofNat 104623580655216, Int.ofNat 56739606657474, Int.negSucc 250380760955981, Int.ofNat 442869602863025,
    Int.negSucc 608068300424971, Int.ofNat 690916586105136, Int.negSucc 656263809108550, Int.ofNat 480683760132104, Int.negSucc 192099799706367, Int.negSucc 133191350164755, Int.ofNat 393915867434577, Int.negSucc 485292892220995,
    Int.ofNat 374388150214112, Int.negSucc 97639932123029, Int.negSucc 193646038715981, Int.ofNat 332375158508309, Int.negSucc 235214442504990, Int.negSucc 4590651179538, Int.ofNat 174862983029224, Int.negSucc 164157513858860,
    Int.ofNat 29311077624420, Int.ofNat 77307516695960, Int.negSucc 77560364994236, Int.ofNat 22091060687453, Int.ofNat 27682067808473, Int.negSucc 40422353367008, Int.ofNat 14925871497238, Int.ofNat 13397779143644,
    Int.negSucc 25574314534778, Int.ofNat 16162711034777, Int.ofNat 16712596630773, Int.negSucc 28255239785849, Int.negSucc 2536831406457, Int.ofNat 22012897162448, Int.negSucc 7067200131106, Int.negSucc 8627043838241,
    Int.ofNat 8657646272467, Int.negSucc 959961123666, Int.negSucc 5016815232643, Int.ofNat 3515115592037, Int.ofNat 1057346616743, Int.negSucc 1895989928835, Int.ofNat 431960066305, Int.ofNat 157689310051,
    Int.negSucc 176689980442, Int.ofNat 190513327126, Int.negSucc 75684042543, Int.negSucc 23391507392, Int.ofNat 22061883479, Int.negSucc 9388998701, Int.ofNat 5826752728, Int.negSucc 1235854757,
    Int.negSucc 47875293, Int.negSucc 38705575, Int.negSucc 36971893, Int.ofNat 13644511, Int.ofNat 377902, Int.ofNat 1194013, Int.ofNat 98755, Int.ofNat 24076,
    Int.ofNat 1080, Int.ofNat 29, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 217024418341668, Int.negSucc 439547019770631, Int.ofNat 461518800896156, Int.negSucc 488528769432861, Int.ofNat 520077892400730, Int.negSucc 536901612330523, Int.ofNat 532326564502489, Int.negSucc 481774505637534,
    Int.ofNat 381254162228807, Int.negSucc 219094398990632, Int.ofNat 18159937041227, Int.ofNat 193097975182831, Int.negSucc 355864605300432, Int.ofNat 419070337213246, Int.negSucc 350538784955643, Int.ofNat 161314279518950,
    Int.ofNat 74124725532635, Int.negSucc 258941369291334, Int.ofNat 289858308858983, Int.negSucc 158717188115376, Int.negSucc 46904654077903, Int.ofNat 180482599052279, Int.negSucc 153419785484366, Int.ofNat 29311077624420,
    Int.ofNat 77984202130670, Int.negSucc 88373131192149, Int.ofNat 29132327394004, Int.ofNat 22388303142034, Int.negSucc 44257596173402, Int.ofNat 27344867324007, Int.ofNat 7929222096478, Int.negSucc 25467982549956,
    Int.ofNat 24236513765866, Int.ofNat 1434238617768, Int.negSucc 30305683879902, Int.ofNat 17536136396932, Int.ofNat 16354674845089, Int.negSucc 22016637130723, Int.negSucc 64682182215, Int.ofNat 15479996886776,
    Int.negSucc 7190905797140, Int.negSucc 6247400874182, Int.ofNat 5839063692343, Int.ofNat 491455783907, Int.negSucc 1852006696191, Int.ofNat 742287028649, Int.negSucc 297152291805, Int.negSucc 111253736782,
    Int.ofNat 335867000852, Int.negSucc 137447391543, Int.negSucc 14451813098, Int.ofNat 18089998706, Int.negSucc 15125622665, Int.ofNat 11176331572, Int.negSucc 2173855004, Int.ofNat 198049698,
    Int.negSucc 140741820, Int.negSucc 82985046, Int.ofNat 22037081, Int.negSucc 187878, Int.ofNat 2704626, Int.ofNat 239239, Int.ofNat 62744, Int.ofNat 2882,
    Int.ofNat 79, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 145510764609290, Int.ofNat 284194257507463, Int.negSucc 267154434637000, Int.ofNat 233518069458279, Int.negSucc 185613476730754, Int.ofNat 115533232745919, Int.negSucc 29872334184027, Int.negSucc 75092919218171,
    Int.ofNat 179972019515735, Int.negSucc 277334681061742, Int.ofNat 332997888907763, Int.negSucc 335369786795154, Int.ofNat 259844924354461, Int.negSucc 123359066451297, Int.negSucc 47951660041359, Int.ofNat 194168724560249,
    Int.negSucc 255995323001314, Int.ofNat 206925126690638, Int.negSucc 60013797148036, Int.negSucc 93009636780390, Int.ofNat 171825302096196, Int.negSucc 126322229929782, Int.ofNat 9948596017014, Int.ofNat 77307516695960,
    Int.negSucc 88373131192149, Int.ofNat 30409716948761, Int.ofNat 24680959006549, Int.negSucc 43144426928019, Int.ofNat 31930551393021, Int.ofNat 2766737614962, Int.negSucc 27324408401932, Int.ofNat 26022779145750,
    Int.negSucc 5397648658984, Int.negSucc 23504341798509, Int.ofNat 28078642121947, Int.ofNat 3740434768430, Int.negSucc 28905347091560, Int.ofNat 11362503415007, Int.ofNat 16614884511525, Int.negSucc 13012412216656,
    Int.negSucc 4378792384107, Int.ofNat 6667338089689, Int.negSucc 1166039999448, Int.negSucc 777574857377, Int.ofNat 1194163659329, Int.negSucc 1066734246496, Int.negSucc 13365550440, Int.ofNat 480933204174,
    Int.negSucc 189786807822, Int.ofNat 18928601925, Int.negSucc 1026095223, Int.negSucc 23708594247, Int.ofNat 18870960186, Int.negSucc 3524047307, Int.ofNat 947516340, Int.negSucc 348678095,
    Int.negSucc 168318756, Int.ofNat 29832909, Int.negSucc 2710996, Int.ofNat 5780462, Int.ofNat 548749, Int.ofNat 154584, Int.ofNat 7262, Int.ofNat 204,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 77113177197929, Int.ofNat 157130344768869, Int.negSucc 171933549718640, Int.ofNat 190979213119192, Int.negSucc 217327337051522, Int.ofNat 241804100403110, Int.negSucc 261949068681223, Int.ofNat 267669614718763,
    Int.negSucc 250751343532352, Int.ofNat 205977460431667, Int.negSucc 126927827292302, Int.ofNat 26841237561691, Int.ofNat 85824395415936, Int.negSucc 172846171240256, Int.ofNat 216475127564977, Int.negSucc 185425158747640,
    Int.ofNat 94056603861367, Int.ofNat 29266756963485, Int.negSucc 126717751517445, Int.ofNat 146334258258614, Int.negSucc 88545395514643, Int.negSucc 12227765327698, Int.ofNat 77977653863068, Int.negSucc 77560364994236,
    Int.ofNat 29132327394004, Int.ofNat 24680959006549, Int.negSucc 41592810949054, Int.ofNat 29100888685064, Int.negSucc 3265484974312, Int.negSucc 23736994568194, Int.ofNat 27309256705468, Int.negSucc 7785111789514,
    Int.negSucc 14456549471836, Int.ofNat 26795064966959, Int.negSucc 10272759933623, Int.negSucc 23166713041288, Int.ofNat 21647778071879, Int.ofNat 8740276114605, Int.negSucc 16100810887257, Int.ofNat 2022511697268,
    Int.ofNat 5108938144325, Int.negSucc 4288405517682, Int.ofNat 1407567890517, Int.ofNat 1863667213430, Int.negSucc 2016301803645, Int.ofNat 71437467665, Int.ofNat 543971322689, Int.negSucc 205094831134,
    Int.ofNat 95239603848, Int.negSucc 41140905523, Int.negSucc 35770411185, Int.ofNat 27843457241, Int.negSucc 5421513559, Int.ofNat 2721876928, Int.negSucc 703776665, Int.negSucc 309148072,
    Int.ofNat 28236307, Int.negSucc 10350064, Int.ofNat 11669647, Int.ofNat 1193370, Int.ofNat 360510, Int.ofNat 17318, Int.ofNat 494, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90144234624150, Int.negSucc 176192820884827, Int.ofNat 172880853917204, Int.negSucc 159894754093363, Int.ofNat 144748290614708, Int.negSucc 116499771728528, Int.ofNat 82211561183803, Int.negSucc 33501368665219,
    Int.negSucc 20527481917325, Int.ofNat 80377699187289, Int.negSucc 132756290554175, Int.ofNat 167499103242500, Int.negSucc 172811128049758, Int.ofNat 137942397846784, Int.negSucc 71312636840786, Int.negSucc 18023383192674,
    Int.ofNat 92879040029265, Int.negSucc 130729769771074, Int.ofNat 109083704722705, Int.negSucc 40773781197609, Int.negSucc 34305328566010, Int.ofNat 79849164537861, Int.negSucc 67262658134347, Int.ofNat 22091060687453,
    Int.ofNat 22388303142034, Int.negSucc 43144426928019, Int.ofNat 29100888685064, Int.negSucc 6236631544934, Int.negSucc 17133197342147, Int.ofNat 30178574983041, Int.negSucc 13499443327076, Int.negSucc 9006606680376,
    Int.ofNat 22698744955650, Int.negSucc 20208022768402, Int.negSucc 10127423413771, Int.ofNat 27452834429661, Int.negSucc 5861410478971, Int.negSucc 15163532069791, Int.ofNat 12018519383873, Int.ofNat 1127420471065,
    Int.negSucc 8480888573825, Int.ofNat 4320127684835, Int.ofNat 2642385976954, Int.negSucc 2847821649197, Int.ofNat 135118809559, Int.ofNat 412534670941, Int.negSucc 169666414979, Int.ofNat 232698636304,
    Int.negSucc 100978431450, Int.negSucc 50586916255, Int.ofNat 34845773414, Int.negSucc 8236607222, Int.ofNat 6310170030, Int.negSucc 1209685812, Int.negSucc 511866067, Int.negSucc 2635599,
    Int.negSucc 29591109, Int.ofNat 22276187, Int.ofNat 2463646, Int.ofNat 796774, Int.ofNat 39127, Int.ofNat 1135, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19117369852636, Int.negSucc 42875269170728, Int.ofNat 48090351966126, Int.negSucc 62213856603274, Int.ofNat 75588793911109, Int.negSucc 95894238523776, Int.ofNat 111543745103667, Int.negSucc 128609551528448,
    Int.ofNat 133590510469867, Int.negSucc 130708965478880, Int.ofNat 108299963656765, Int.negSucc 71475181745649, Int.ofNat 19321808275576, Int.ofNat 37958387424530, Int.negSucc 84316021582551, Int.ofNat 110119859618453,
    Int.negSucc 96135423489682, Int.ofNat 55003577358948, Int.ofNat 8216231342752, Int.negSucc 57429104835877, Int.ofNat 74295581228242, Int.negSucc 54601474772703, Int.ofNat 7092708228476, Int.ofNat 27682067808473,
    Int.negSucc 44257596173402, Int.ofNat 31930551393021, Int.negSucc 3265484974312, Int.negSucc 17133197342147, Int.ofNat 31849178463379, Int.negSucc 20353844278300, Int.negSucc 7957406791607, Int.ofNat 23742342521247,
    Int.negSucc 23907744296108, Int.negSucc 62709153476, Int.ofNat 27575567841308, Int.negSucc 19875788777299, Int.negSucc 10314496802710, Int.ofNat 21787792501005, Int.negSucc 4525660397701, Int.negSucc 12169386119600,
    Int.ofNat 7264015513620, Int.ofNat 3036677723075, Int.negSucc 3200399538503, Int.ofNat 289336666461, Int.negSucc 15628607196, Int.negSucc 111433667058, Int.ofNat 438415389315, Int.negSucc 165635776766,
    Int.negSucc 64108519466, Int.ofNat 33701003279, Int.negSucc 12901244307, Int.ofNat 12736373096, Int.negSucc 1772919750, Int.negSucc 753499951, Int.negSucc 100251558, Int.negSucc 72394911,
    Int.ofNat 40247347, Int.ofNat 4833767, Int.ofNat 1670610, Int.ofNat 83844, Int.ofNat 2473, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49564108937282, Int.ofNat 99764322419058, Int.negSucc 97859370138429, Int.ofNat 96757370726472, Int.negSucc 91014382828810, Int.ofNat 84847954949796, Int.negSucc 70459899504663, Int.ofNat 54685692799580,
    Int.negSucc 27875430743838, Int.ofNat 1695997990974, Int.ofNat 33098303898871, Int.negSucc 58990746818709, Int.ofNat 82533866680662, Int.negSucc 85277543386106, Int.ofNat 73010307547058, Int.negSucc 40086266752652,
    Int.negSucc 3574453924867, Int.ofNat 41143544070582, Int.negSucc 65811578691468, Int.ofNat 56606313370480, Int.negSucc 30346646477567, Int.negSucc 9754666128492, Int.ofNat 37461850605331, Int.negSucc 40422353367008,
    Int.ofNat 27344867324007, Int.ofNat 2766737614962, Int.negSucc 23736994568194, Int.ofNat 30178574983041, Int.negSucc 20353844278300, Int.negSucc 8255369401083, Int.ofNat 27656997685835, Int.negSucc 23413363136054,
    Int.ofNat 1869324740266, Int.ofNat 23474787530012, Int.negSucc 26444077221625, Int.negSucc 2859217285553, Int.ofNat 26543597181932, Int.negSucc 10782791006541, Int.negSucc 13002559599731, Int.ofNat 9591803176630,
    Int.ofNat 2163356116046, Int.negSucc 2826302106858, Int.ofNat 810825272545, Int.negSucc 774017321834, Int.negSucc 119916857225, Int.ofNat 695050935438, Int.negSucc 202659003497, Int.negSucc 66677309352,
    Int.ofNat 15301356909, Int.negSucc 21325616164, Int.ofNat 23105580511, Int.negSucc 2126938838, Int.negSucc 953607764, Int.negSucc 326012050, Int.negSucc 158700490, Int.ofNat 68891116,
    Int.ofNat 9023229, Int.ofNat 3326211, Int.ofNat 170580, Int.ofNat 5116, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4806975920755, Int.negSucc 6078684822800, Int.ofNat 4489552423627, Int.ofNat 3954354056380, Int.negSucc 10754470469793, Int.ofNat 23321764756274, Int.negSucc 34240521955712, Int.ofNat 47811819052113,
    Int.negSucc 58497133211326, Int.ofNat 65761957258740, Int.negSucc 67691596291319, Int.ofNat 58854938315435, Int.negSucc 44204616762299, Int.ofNat 16713524741875, Int.ofNat 9294480015316, Int.negSucc 37944012560602,
    Int.ofNat 51093608627431, Int.negSucc 51165635478195, Int.ofNat 33128470770365, Int.negSucc 3298418825185, Int.negSucc 21927839045269, Int.ofNat 39038830722728, Int.negSucc 33332879495021, Int.ofNat 14925871497238,
    Int.ofNat 7929222096478, Int.negSucc 27324408401932, Int.ofNat 27309256705468, Int.negSucc 13499443327076, Int.negSucc 7957406791607, Int.ofNat 27656997685835, Int.negSucc 22610134068746, Int.negSucc 381609589122,
    Int.ofNat 18584642245014, Int.negSucc 24944183604836, Int.ofNat 5114210792737, Int.ofNat 24028284299934, Int.negSucc 16697375633505, Int.negSucc 9207843895433, Int.ofNat 11023372005245, Int.negSucc 892166741201,
    Int.negSucc 1739110816909, Int.ofNat 2080009565476, Int.negSucc 1783345758367, Int.negSucc 338373141989, Int.ofNat 952620926006, Int.negSucc 164756383544, Int.negSucc 41804591096, Int.negSucc 31149596940,
    Int.negSucc 36708538165, Int.ofNat 38319829492, Int.negSucc 1766011458, Int.negSucc 944341806, Int.negSucc 768556734, Int.negSucc 318550688, Int.ofNat 111826068, Int.ofNat 16041232,
    Int.ofNat 6294093, Int.ofNat 329788, Int.ofNat 10062, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25804587483278, Int.negSucc 53967660117471, Int.ofNat 52636213049291, Int.negSucc 55682858207732, Int.ofNat 54241197420392, Int.negSucc 56068353965716, Int.ofNat 51990371974528, Int.negSucc 49271212581625,
    Int.ofNat 39437587531013, Int.negSucc 28952212275665, Int.ofNat 12377247068957, Int.ofNat 5064651896799, Int.negSucc 22819667253236, Int.ofNat 38181910716083, Int.negSucc 44112986672538, Int.ofNat 43511990471577,
    Int.negSucc 28364996895353, Int.ofNat 9440359616936, Int.ofNat 13967115730213, Int.negSucc 30324702127889, Int.ofNat 33159227844304, Int.negSucc 26047581056710, Int.ofNat 4580542570572, Int.ofNat 13397779143644,
    Int.negSucc 25467982549956, Int.ofNat 26022779145750, Int.negSucc 7785111789514, Int.negSucc 9006606680376, Int.ofNat 23742342521247, Int.negSucc 23413363136054, Int.negSucc 381609589122, Int.ofNat 16452549425649,
    Int.negSucc 21158088399464, Int.ofNat 11228940755214, Int.ofNat 16766923870819, Int.negSucc 21554862793762, Int.negSucc 1153176314207, Int.ofNat 11693490862716, Int.negSucc 6437551320074, Int.negSucc 225491301950,
    Int.ofNat 4392488346055, Int.negSucc 2858669137194, Int.negSucc 916590947072, Int.ofNat 1134796644007, Int.negSucc 1541794650, Int.ofNat 32100590703, Int.negSucc 115524142668, Int.negSucc 63424509609,
    Int.ofNat 58719748430, Int.ofNat 67767533, Int.negSucc 452922267, Int.negSucc 1540200765, Int.negSucc 592574427, Int.ofNat 172317837, Int.ofNat 27183909, Int.ofNat 11328220,
    Int.ofNat 606384, Int.ofNat 18827, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 12369157224988, Int.ofNat 25759495741972, Int.negSucc 22096017975419, Int.ofNat 20539192557759, Int.negSucc 13742062594171, Int.ofNat 9366646991915, Int.ofNat 878041862090, Int.negSucc 7779083483455,
    Int.ofNat 20238992974268, Int.negSucc 27445882110563, Int.ofNat 37760682643322, Int.negSucc 40336365683473, Int.ofNat 41348301854184, Int.negSucc 34062852334920, Int.ofNat 21096799473910, Int.negSucc 5398167021086,
    Int.negSucc 14920176153434, Int.ofNat 26028216956662, Int.negSucc 35355802234613, Int.ofNat 28015027255698, Int.negSucc 15298301384941, Int.negSucc 3148752300399, Int.ofNat 22249218969114, Int.negSucc 25574314534778,
    Int.ofNat 24236513765866, Int.negSucc 5397648658984, Int.negSucc 14456549471836, Int.ofNat 22698744955650, Int.negSucc 23907744296108, Int.ofNat 1869324740266, Int.ofNat 18584642245014, Int.negSucc 21158088399464,
    Int.ofNat 13524271345530, Int.ofNat 10682343073309, Int.negSucc 24776904207800, Int.ofNat 8156195564625, Int.ofNat 11933151126239, Int.negSucc 13635293224673, Int.ofNat 1299991818280, Int.ofNat 7716326326747,
    Int.negSucc 3779823639223, Int.negSucc 1934172339083, Int.ofNat 1164212318233, Int.ofNat 321313456268, Int.ofNat 175721433905, Int.negSucc 243277556624, Int.negSucc 106180202176, Int.ofNat 83777224848,
    Int.ofNat 4296890822, Int.ofNat 884058234, Int.negSucc 2762951804, Int.negSucc 1029228413, Int.ofNat 252367817, Int.ofNat 43949471, Int.ofNat 19406102, Int.ofNat 1061173,
    Int.ofNat 33535, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14610554789875, Int.ofNat 30585827068350, Int.negSucc 30888637898114, Int.ofNat 33425999192244, Int.negSucc 35139167106358, Int.ofNat 37500314554364, Int.negSucc 39453523894115, Int.ofNat 39235992502617,
    Int.negSucc 39229606977419, Int.ofNat 33347128769858, Int.negSucc 28872300364356, Int.ofNat 15501362328398, Int.negSucc 6090298323761, Int.negSucc 11667941296899, Int.ofNat 21406294044796, Int.negSucc 33324224200092,
    Int.ofNat 34487771060145, Int.negSucc 29026701241751, Int.ofNat 17499222928500, Int.ofNat 3456351934715, Int.negSucc 16702819445452, Int.ofNat 31167688054231, Int.negSucc 28038457043070, Int.ofNat 16162711034777,
    Int.ofNat 1434238617768, Int.negSucc 23504341798509, Int.ofNat 26795064966959, Int.negSucc 20208022768402, Int.negSucc 62709153476, Int.ofNat 23474787530012, Int.negSucc 24944183604836, Int.ofNat 11228940755214,
    Int.ofNat 10682343073309, Int.negSucc 25911593114682, Int.ofNat 14389373274410, Int.ofNat 12008616368788, Int.negSucc 20523388571361, Int.ofNat 2497244974751, Int.ofNat 11542759881122, Int.negSucc 4393545010671,
    Int.negSucc 3327910586609, Int.ofNat 1000090634479, Int.ofNat 801874420815, Int.ofNat 399175520786, Int.negSucc 412153440390, Int.negSucc 168362794955, Int.ofNat 111992227051, Int.ofNat 11793936688,
    Int.ofNat 3457637354, Int.negSucc 4542741937, Int.negSucc 1677425722, Int.ofNat 351764487, Int.ofNat 67842731, Int.ofNat 31661708, Int.ofNat 1768621, Int.ofNat 56909,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13116630908551, Int.negSucc 29268938764050, Int.ofNat 24766822068825, Int.negSucc 26216628732920, Int.ofNat 19871039143323, Int.negSucc 19108107807281, Int.ofNat 10424270577483, Int.negSucc 6723475161890,
    Int.negSucc 4052569923362, Int.ofNat 10530908804001, Int.negSucc 21130346613495, Int.ofNat 28009640438310, Int.negSucc 33367283115385, Int.ofNat 35736189831420, Int.negSucc 29950153083616, Int.ofNat 23381082412679,
    Int.negSucc 6056535051856, Int.negSucc 6949552945941, Int.ofNat 24196461922242, Int.negSucc 31388520025377, Int.ofNat 30425403212260, Int.negSucc 20961897096655, Int.negSucc 258246560066, Int.ofNat 16712596630773,
    Int.negSucc 30305683879902, Int.ofNat 28078642121947, Int.negSucc 10272759933623, Int.negSucc 10127423413771, Int.ofNat 27575567841308, Int.negSucc 26444077221625, Int.ofNat 5114210792737, Int.ofNat 16766923870819,
    Int.negSucc 24776904207800, Int.ofNat 14389373274410, Int.ofNat 12028004996744, Int.negSucc 24761551318531, Int.ofNat 3214394015039, Int.ofNat 14964244584298, Int.negSucc 4684115274323, Int.negSucc 4866548684410,
    Int.ofNat 669925768025, Int.ofNat 1389800959575, Int.ofNat 692064728903, Int.negSucc 610382344191, Int.negSucc 249932302900, Int.ofNat 141095932833, Int.ofNat 23062670523, Int.ofNat 7572087402,
    Int.negSucc 6934575731, Int.negSucc 2574249551, Int.ofNat 467422435, Int.ofNat 100062939, Int.ofNat 49225669, Int.ofNat 2808987, Int.ofNat 92059, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9715134149679, Int.negSucc 19273124373081, Int.ofNat 21000632631087, Int.negSucc 22059540630111, Int.ofNat 25283260761574, Int.negSucc 26737711693348, Int.ofNat 30726061096436, Int.negSucc 31080089930063,
    Int.ofNat 34101524877620, Int.negSucc 31168916503974, Int.ofNat 30555387192293, Int.negSucc 22321895950170, Int.ofNat 15801591623382, Int.negSucc 2730831983042, Int.negSucc 8598966829287, Int.ofNat 20834643338562,
    Int.negSucc 29964829076925, Int.ofNat 31479292706446, Int.negSucc 28663270443766, Int.ofNat 14602878453694, Int.ofNat 1022439533374, Int.negSucc 18510602053345, Int.ofNat 30185760535683, Int.negSucc 28255239785849,
    Int.ofNat 17536136396932, Int.ofNat 3740434768430, Int.negSucc 23166713041288, Int.ofNat 27452834429661, Int.negSucc 19875788777299, Int.negSucc 2859217285553, Int.ofNat 24028284299934, Int.negSucc 21554862793762,
    Int.ofNat 8156195564625, Int.ofNat 12008616368788, Int.negSucc 24761551318531, Int.ofNat 3446822843702, Int.ofNat 16995418670200, Int.negSucc 4760844642500, Int.negSucc 6200581464564, Int.ofNat 274080513428,
    Int.ofNat 1989986610777, Int.ofNat 1018449772767, Int.negSucc 817321586995, Int.negSucc 345659341570, Int.ofNat 168534319128, Int.ofNat 37900073854, Int.ofNat 13300689123, Int.negSucc 9906198901,
    Int.negSucc 3729351320, Int.ofNat 593338424, Int.ofNat 141106771, Int.ofNat 72966642, Int.ofNat 4253609, Int.ofNat 142033, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12413588182896, Int.ofNat 25693812846438, Int.negSucc 23995462429202, Int.ofNat 23747366122765, Int.negSucc 21062957659997, Int.ofNat 18991494536752, Int.negSucc 14906269136687, Int.ofNat 10153843744027,
    Int.negSucc 4441186184223, Int.negSucc 3259626638934, Int.ofNat 9834225324817, Int.negSucc 18934254553678, Int.ofNat 23773320122072, Int.negSucc 29957621387306, Int.ofNat 28963535220396, Int.negSucc 26472596165143,
    Int.ofNat 17228635440388, Int.negSucc 4269873407084, Int.negSucc 8618788013663, Int.ofNat 23295682564091, Int.negSucc 27523187675060, Int.ofNat 27643637907193, Int.negSucc 15761079316323, Int.negSucc 2536831406457,
    Int.ofNat 16354674845089, Int.negSucc 28905347091560, Int.ofNat 21647778071879, Int.negSucc 5861410478971, Int.negSucc 10314496802710, Int.ofNat 26543597181932, Int.negSucc 16697375633505, Int.negSucc 1153176314207,
    Int.ofNat 11933151126239, Int.negSucc 20523388571361, Int.ofNat 3214394015039, Int.ofNat 16995418670200, Int.negSucc 4765282707658, Int.negSucc 6977917705343, Int.negSucc 46684209652, Int.ofNat 2483961126794,
    Int.ofNat 1321248869948, Int.negSucc 1006681648280, Int.negSucc 444692866378, Int.ofNat 192058509630, Int.ofNat 55171777550, Int.ofNat 20358665052, Int.negSucc 13311667442, Int.negSucc 5109857610,
    Int.ofNat 721336901, Int.ofNat 190363371, Int.ofNat 103162188, Int.ofNat 6144102, Int.ofNat 209105, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6395802284731, Int.ofNat 10668577344161, Int.negSucc 14035408395023, Int.ofNat 13130516600351, Int.negSucc 17519583512538, Int.ofNat 17590445674478, Int.negSucc 22299843659917, Int.ofNat 22740336682609,
    Int.negSucc 26259091845709, Int.ofNat 25932729532189, Int.negSucc 25873273300784, Int.ofNat 23296959749937, Int.negSucc 17268508877500, Int.ofNat 11642071366162, Int.ofNat 362526599132, Int.negSucc 7329116133455,
    Int.ofNat 19991297128706, Int.negSucc 23256427549193, Int.ofNat 26467841498586, Int.negSucc 21215984062636, Int.ofNat 8848759150956, Int.ofNat 1653012275917, Int.negSucc 19200461977563, Int.ofNat 22012897162448,
    Int.negSucc 22016637130723, Int.ofNat 11362503415007, Int.ofNat 8740276114605, Int.negSucc 15163532069791, Int.ofNat 21787792501005, Int.negSucc 10782791006541, Int.negSucc 9207843895433, Int.ofNat 11693490862716,
    Int.negSucc 13635293224673, Int.ofNat 2497244974751, Int.ofNat 14964244584298, Int.negSucc 4760844642500, Int.negSucc 6977917705343, Int.negSucc 169775833629, Int.ofNat 2763303744829, Int.ofNat 1536787971520,
    Int.negSucc 1151591886789, Int.negSucc 532133215226, Int.ofNat 210169976927, Int.ofNat 72831988230, Int.ofNat 28052628109, Int.negSucc 16886682140, Int.negSucc 6631198176, Int.ofNat 842485277,
    Int.ofNat 245814415, Int.ofNat 139169247, Int.ofNat 8468898, Int.ofNat 293877, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10943918494046, Int.negSucc 20326928699271, Int.ofNat 21550413810318, Int.negSucc 19224126993252, Int.ofNat 20191386275679, Int.negSucc 16382430553854, Int.ofNat 16851392080121, Int.negSucc 10773610952301,
    Int.ofNat 10323630745081, Int.negSucc 1673483732020, Int.ofNat 81877130483, Int.ofNat 10009043961002, Int.negSucc 12162585727900, Int.ofNat 20223018046187, Int.negSucc 21174603171449, Int.ofNat 21945037807807,
    Int.negSucc 19603272208506, Int.ofNat 9826134927359, Int.negSucc 4424543069073, Int.negSucc 11015162007607, Int.ofNat 14784455551263, Int.negSucc 21776418366865, Int.ofNat 18480545265570, Int.negSucc 7067200131106,
    Int.negSucc 64682182215, Int.ofNat 16614884511525, Int.negSucc 16100810887257, Int.ofNat 12018519383873, Int.negSucc 4525660397701, Int.negSucc 13002559599731, Int.ofNat 11023372005245, Int.negSucc 6437551320074,
    Int.ofNat 1299991818280, Int.ofNat 11542759881122, Int.negSucc 4684115274323, Int.negSucc 6200581464564, Int.negSucc 46684209652, Int.ofNat 2763303744829, Int.ofNat 1614970021678, Int.negSucc 1230170626280,
    Int.negSucc 592503227792, Int.ofNat 222225399464, Int.ofNat 88252670000, Int.ofNat 35352883903, Int.negSucc 20273467988, Int.negSucc 8159147672, Int.ofNat 948749827, Int.ofNat 303960813,
    Int.ofNat 179197462, Int.ofNat 11143287, Int.ofNat 394415, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3013316854977, Int.negSucc 2153503411253, Int.ofNat 6917824019333, Int.negSucc 4083832171749, Int.ofNat 9476532661744, Int.negSucc 7793510211759, Int.ofNat 13222680483252, Int.negSucc 12696081993321,
    Int.ofNat 16966512450626, Int.negSucc 17310230173890, Int.ofNat 18520331932701, Int.negSucc 19002093760843, Int.ofNat 15075742392250, Int.negSucc 14700748853442, Int.ofNat 5036580237816, Int.negSucc 3348411027332,
    Int.negSucc 8791097212358, Int.ofNat 10672496409538, Int.negSucc 17530452030788, Int.ofNat 17202013178036, Int.negSucc 11597627931632, Int.ofNat 8341174616092, Int.ofNat 6206369520566, Int.negSucc 8627043838241,
    Int.ofNat 15479996886776, Int.negSucc 13012412216656, Int.ofNat 2022511697268, Int.ofNat 1127420471065, Int.negSucc 12169386119600, Int.ofNat 9591803176630, Int.negSucc 892166741201, Int.negSucc 225491301950,
    Int.ofNat 7716326326747, Int.negSucc 4393545010671, Int.negSucc 4866548684410, Int.ofNat 274080513428, Int.ofNat 2483961126794, Int.ofNat 1536787971520, Int.negSucc 1230170626280, Int.negSucc 614083399758,
    Int.ofNat 228184337667, Int.ofNat 98811275411, Int.ofNat 41094843800, Int.negSucc 23074831387, Int.negSucc 9525944614, Int.ofNat 1034301793, Int.ofNat 360065354, Int.ofNat 220294002,
    Int.ofNat 14000540, Int.ofNat 505660, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 8024938505474, Int.ofNat 14429493366477, Int.negSucc 16090997019360, Int.ofNat 14039085358092, Int.negSucc 15977974614416, Int.ofNat 12837522453911, Int.negSucc 15015324500031, Int.ofNat 10084881437351,
    Int.negSucc 12170341635192, Int.ofNat 5059734023639, Int.negSucc 6516390858634, Int.negSucc 2203591682415, Int.ofNat 1816785221155, Int.negSucc 9894468417114, Int.ofNat 10449766486999, Int.negSucc 14006923562648,
    Int.ofNat 14572689668867, Int.negSucc 10222973185508, Int.ofNat 9722743262671, Int.ofNat 1162740090658, Int.negSucc 2494179644528, Int.ofNat 11288148330075, Int.negSucc 11599478358020, Int.ofNat 8657646272467,
    Int.negSucc 7190905797140, Int.negSucc 4378792384107, Int.ofNat 5108938144325, Int.negSucc 8480888573825, Int.ofNat 7264015513620, Int.ofNat 2163356116046, Int.negSucc 1739110816909, Int.ofNat 4392488346055,
    Int.negSucc 3779823639223, Int.negSucc 3327910586609, Int.ofNat 669925768025, Int.ofNat 1989986610777, Int.ofNat 1321248869948, Int.negSucc 1151591886789, Int.negSucc 592503227792, Int.ofNat 228184337667,
    Int.ofNat 102569080497, Int.ofNat 44262222371, Int.negSucc 24927286312, Int.negSucc 10558993962, Int.ofNat 1095990967, Int.ofNat 408727634, Int.ofNat 258612787, Int.ofNat 16800648,
    Int.ofNat 619434, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 166449514103, Int.negSucc 3798303747696, Int.negSucc 890336148358, Int.negSucc 2576866772503, Int.negSucc 2539096380069, Int.negSucc 92309296672, Int.negSucc 5128259627145, Int.ofNat 3560962948612,
    Int.negSucc 8159224617933, Int.ofNat 7818439944143, Int.negSucc 10532970891516, Int.ofNat 11300364711120, Int.negSucc 10560513390081, Int.ofNat 11862270426078, Int.negSucc 6713291606563, Int.ofNat 7646050790983,
    Int.ofNat 668778730489, Int.negSucc 739142193276, Int.ofNat 7771133027362, Int.negSucc 8517824521330, Int.ofNat 8653188547200, Int.negSucc 9002251504845, Int.ofNat 1423638506733, Int.negSucc 959961123666,
    Int.negSucc 6247400874182, Int.ofNat 6667338089689, Int.negSucc 4288405517682, Int.ofNat 4320127684835, Int.ofNat 3036677723075, Int.negSucc 2826302106858, Int.ofNat 2080009565476, Int.negSucc 2858669137194,
    Int.negSucc 1934172339083, Int.ofNat 1000090634479, Int.ofNat 1389800959575, Int.ofNat 1018449772767, Int.negSucc 1006681648280, Int.negSucc 532133215226, Int.ofNat 222225399464, Int.ofNat 98811275411,
    Int.ofNat 44262222371, Int.negSucc 25575423916, Int.negSucc 11115838421, Int.ofNat 1132868408, Int.ofNat 444711382, Int.ofNat 289965633, Int.ofNat 19259279, Int.ofNat 725191,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4363049024439, Int.negSucc 8425428559711, Int.ofNat 8948460972098, Int.negSucc 8493971141960, Int.ofNat 9488739512849, Int.negSucc 8393616172110, Int.ofNat 9948702509416, Int.negSucc 7667913508694,
    Int.ofNat 9649227966905, Int.negSucc 5753999000459, Int.ofNat 7759500685969, Int.negSucc 2306250086159, Int.ofNat 3736629747260, Int.ofNat 2239077207826, Int.negSucc 1897733872921, Int.ofNat 6170735358631,
    Int.negSucc 6914367353297, Int.ofNat 6906234236360, Int.negSucc 7995366484563, Int.ofNat 3066123054521, Int.negSucc 3487254960733, Int.negSucc 2826687463217, Int.ofNat 3388426443267, Int.negSucc 5016815232643,
    Int.ofNat 5839063692343, Int.negSucc 1166039999448, Int.ofNat 1407567890517, Int.ofNat 2642385976954, Int.negSucc 3200399538503, Int.ofNat 810825272545, Int.negSucc 1783345758367, Int.negSucc 916590947072,
    Int.ofNat 1164212318233, Int.ofNat 801874420815, Int.ofNat 692064728903, Int.negSucc 817321586995, Int.negSucc 444692866378, Int.ofNat 210169976927, Int.ofNat 88252670000, Int.ofNat 41094843800,
    Int.negSucc 24927286312, Int.negSucc 11115838421, Int.ofNat 1145094289, Int.ofNat 463855851, Int.ofNat 310558836, Int.ofNat 21093496, Int.ofNat 811523, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1302135642155, Int.ofNat 5540939027492, Int.negSucc 2329730375578, Int.ofNat 4987032797999, Int.negSucc 1485369196642, Int.ofNat 3771379874491, Int.negSucc 48340983236, Int.ofNat 1764115693549,
    Int.ofNat 1888826550301, Int.negSucc 1000287366891, Int.ofNat 3947574548540, Int.negSucc 4059687963950, Int.ofNat 5348132138871, Int.negSucc 6341058192969, Int.ofNat 5081682845849, Int.negSucc 6400522954071,
    Int.ofNat 2599463284528, Int.negSucc 3409845929346, Int.negSucc 1189126396929, Int.ofNat 1447474636610, Int.negSucc 3721713540050, Int.ofNat 4749111303155, Int.negSucc 2757514507624, Int.ofNat 3515115592037,
    Int.ofNat 491455783907, Int.negSucc 777574857377, Int.ofNat 1863667213430, Int.negSucc 2847821649197, Int.ofNat 289336666461, Int.negSucc 774017321834, Int.negSucc 338373141989, Int.ofNat 1134796644007,
    Int.ofNat 321313456268, Int.ofNat 399175520786, Int.negSucc 610382344191, Int.negSucc 345659341570, Int.ofNat 192058509630, Int.ofNat 72831988230, Int.ofNat 35352883903, Int.negSucc 23074831387,
    Int.negSucc 10558993962, Int.ofNat 1132868408, Int.ofNat 463855851, Int.ofNat 317740756, Int.ofNat 22074589, Int.ofNat 868141, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1369491959000, Int.ofNat 3379830515835, Int.negSucc 2960522961996, Int.ofNat 3608539089451, Int.negSucc 3579529414866, Int.ofNat 3964826463184, Int.negSucc 4436690787338, Int.ofNat 4231829911608,
    Int.negSucc 5209438482962, Int.ofNat 4082241435572, Int.negSucc 5395921881386, Int.ofNat 3168656857859, Int.negSucc 4438280240055, Int.ofNat 1357744930909, Int.negSucc 2080375639162, Int.negSucc 944960717156,
    Int.ofNat 1123077150650, Int.negSucc 2676669075562, Int.ofNat 3608232645221, Int.negSucc 2665521532541, Int.ofNat 3611263872337, Int.negSucc 852375158727, Int.ofNat 976525735173, Int.ofNat 1057346616743,
    Int.negSucc 1852006696191, Int.ofNat 1194163659329, Int.negSucc 2016301803645, Int.ofNat 135118809559, Int.negSucc 15628607196, Int.negSucc 119916857225, Int.ofNat 952620926006, Int.negSucc 1541794650,
    Int.ofNat 175721433905, Int.negSucc 412153440390, Int.negSucc 249932302900, Int.ofNat 168534319128, Int.ofNat 55171777550, Int.ofNat 28052628109, Int.negSucc 20273467988, Int.negSucc 9525944614,
    Int.ofNat 1095990967, Int.ofNat 444711382, Int.ofNat 310558836, Int.ofNat 22074589, Int.ofNat 887871, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1391059242691, Int.negSucc 4206778908258, Int.ofNat 2701858243963, Int.negSucc 4091728510759, Int.ofNat 2433791914426, Int.negSucc 3771640203264, Int.ofNat 1909684305204, Int.negSucc 3093155536089,
    Int.ofNat 1066089932102, Int.negSucc 1911983981406, Int.negSucc 72197593397, Int.negSucc 229121398627, Int.negSucc 1291878259944, Int.ofNat 1639541994668, Int.negSucc 2155392048070, Int.ofNat 2996271896047,
    Int.negSucc 2162734701089, Int.ofNat 3022321233072, Int.negSucc 1161876847322, Int.ofNat 1454494320457, Int.ofNat 267208482341, Int.negSucc 771292412806, Int.ofNat 1061929043317, Int.negSucc 1895989928835,
    Int.ofNat 742287028649, Int.negSucc 1066734246496, Int.ofNat 71437467665, Int.ofNat 412534670941, Int.negSucc 111433667058, Int.ofNat 695050935438, Int.negSucc 164756383544, Int.ofNat 32100590703,
    Int.negSucc 243277556624, Int.negSucc 168362794955, Int.ofNat 141095932833, Int.ofNat 37900073854, Int.ofNat 20358665052, Int.negSucc 16886682140, Int.negSucc 8159147672, Int.ofNat 1034301793,
    Int.ofNat 408727634, Int.ofNat 289965633, Int.ofNat 21093496, Int.ofNat 868141, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 252025678818, Int.negSucc 231880348027, Int.negSucc 371889018260, Int.negSucc 412455853614, Int.ofNat 21464044446, Int.negSucc 752142019807, Int.ofNat 651944216481, Int.negSucc 1191276772623,
    Int.ofNat 1434651512124, Int.negSucc 1609196191926, Int.ofNat 2176959741119, Int.negSucc 1820945868924, Int.ofNat 2569207484805, Int.negSucc 1631341258756, Int.ofNat 2280541900985, Int.negSucc 966988676212,
    Int.ofNat 1196340911032, Int.negSucc 27339462651, Int.negSucc 311334636316, Int.ofNat 719154248243, Int.negSucc 1396756277506, Int.ofNat 850597471934, Int.negSucc 1323991911248, Int.ofNat 431960066305,
    Int.negSucc 297152291805, Int.negSucc 13365550440, Int.ofNat 543971322689, Int.negSucc 169666414979, Int.ofNat 438415389315, Int.negSucc 202659003497, Int.negSucc 41804591096, Int.negSucc 115524142668,
    Int.negSucc 106180202176, Int.ofNat 111992227051, Int.ofNat 23062670523, Int.ofNat 13300689123, Int.negSucc 13311667442, Int.negSucc 6631198176, Int.ofNat 948749827, Int.ofNat 360065354,
    Int.ofNat 258612787, Int.ofNat 19259279, Int.ofNat 811523, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 719532694957, Int.ofNat 1872688703086, Int.negSucc 1451378384545, Int.ofNat 1939685117421, Int.negSucc 1472598996795, Int.ofNat 2028777379451, Int.negSucc 1457015466380, Int.ofNat 2050349549570,
    Int.negSucc 1336946728891, Int.ofNat 1882035855677, Int.negSucc 1046246107587, Int.ofNat 1411187347694, Int.negSucc 565060587633, Int.ofNat 618109928843, Int.ofNat 27480723142, Int.negSucc 328611139806,
    Int.ofNat 538756787898, Int.negSucc 1057271424461, Int.ofNat 745829302742, Int.negSucc 1173368600319, Int.ofNat 569527896831, Int.negSucc 611903801003, Int.ofNat 186596286094, Int.ofNat 157689310051,
    Int.negSucc 111253736782, Int.ofNat 480933204174, Int.negSucc 205094831134, Int.ofNat 232698636304, Int.negSucc 165635776766, Int.negSucc 66677309352, Int.negSucc 31149596940, Int.negSucc 63424509609,
    Int.ofNat 83777224848, Int.ofNat 11793936688, Int.ofNat 7572087402, Int.negSucc 9906198901, Int.negSucc 5109857610, Int.ofNat 842485277, Int.ofNat 303960813, Int.ofNat 220294002,
    Int.ofNat 16800648, Int.ofNat 725191, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 622164020397, Int.negSucc 810591095694, Int.ofNat 1202526718612, Int.negSucc 744912112203, Int.ofNat 1068298123301, Int.negSucc 605656833904, Int.ofNat 820926215740, Int.negSucc 385100963768,
    Int.ofNat 445808560505, Int.negSucc 91092947338, Int.negSucc 36028246399, Int.ofNat 235028625422, Int.negSucc 537012405693, Int.ofNat 510923480206, Int.negSucc 897735972340, Int.ofNat 635009660022,
    Int.negSucc 944098675142, Int.ofNat 545155137209, Int.negSucc 614477262166, Int.ofNat 283040244146, Int.negSucc 77313999114, Int.negSucc 6439942572, Int.ofNat 320138826003, Int.negSucc 176689980442,
    Int.ofNat 335867000852, Int.negSucc 189786807822, Int.ofNat 95239603848, Int.negSucc 100978431450, Int.negSucc 64108519466, Int.ofNat 15301356909, Int.negSucc 36708538165, Int.ofNat 58719748430,
    Int.ofNat 4296890822, Int.ofNat 3457637354, Int.negSucc 6934575731, Int.negSucc 3729351320, Int.ofNat 721336901, Int.ofNat 245814415, Int.ofNat 179197462, Int.ofNat 14000540,
    Int.ofNat 619434, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 49600612444, Int.negSucc 133774761676, Int.ofNat 124917219239, Int.negSucc 207972407548, Int.ofNat 198464342784, Int.negSucc 345992933136, Int.ofNat 307431494712, Int.negSucc 521885800616,
    Int.ofNat 427101369685, Int.negSucc 687760447811, Int.ofNat 519137441666, Int.negSucc 774925347407, Int.ofNat 538518831501, Int.negSucc 713792471085, Int.ofNat 452919053941, Int.negSucc 476971788770,
    Int.ofNat 269193219460, Int.negSucc 126575670178, Int.ofNat 46856254574, Int.ofNat 183675432654, Int.negSucc 125224551294, Int.ofNat 296559799267, Int.negSucc 184858341985, Int.ofNat 190513327126,
    Int.negSucc 137447391543, Int.ofNat 18928601925, Int.negSucc 41140905523, Int.negSucc 50586916255, Int.ofNat 33701003279, Int.negSucc 21325616164, Int.ofNat 38319829492, Int.ofNat 67767533,
    Int.ofNat 884058234, Int.negSucc 4542741937, Int.negSucc 2574249551, Int.ofNat 593338424, Int.ofNat 190363371, Int.ofNat 139169247, Int.ofNat 11143287, Int.ofNat 505660,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 305488212481, Int.ofNat 449492627432, Int.negSucc 615315605259, Int.ofNat 456357572375, Int.negSucc 622453315155, Int.ofNat 462221254984, Int.negSucc 615532202007, Int.ofNat 452588161045,
    Int.negSucc 570173653563, Int.ofNat 409992333442, Int.negSucc 463136254423, Int.ofNat 321363907415, Int.negSucc 287386494042, Int.ofNat 188278164791, Int.negSucc 68863584239, Int.ofNat 34838600715,
    Int.ofNat 128989438045, Int.negSucc 95698467461, Int.ofNat 230095184434, Int.negSucc 160747097302, Int.ofNat 199252699088, Int.negSucc 145585454186, Int.ofNat 83944410779, Int.negSucc 75684042543,
    Int.negSucc 14451813098, Int.negSucc 1026095223, Int.negSucc 35770411185, Int.ofNat 34845773414, Int.negSucc 12901244307, Int.ofNat 23105580511, Int.negSucc 1766011458, Int.negSucc 452922267,
    Int.negSucc 2762951804, Int.negSucc 1677425722, Int.ofNat 467422435, Int.ofNat 141106771, Int.ofNat 103162188, Int.ofNat 8468898, Int.ofNat 394415, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 152189929778, Int.negSucc 350733776503, Int.ofNat 296540842812, Int.negSucc 326934239145, Int.ofNat 271760375398, Int.negSucc 276781801649, Int.ofNat 227155711892, Int.negSucc 197896168878,
    Int.ofNat 160877447166, Int.negSucc 93108230366, Int.ofNat 75995311527, Int.ofNat 23937199781, Int.negSucc 16005096098, Int.ofNat 126680258924, Int.negSucc 95079389184, Int.ofNat 182538285512,
    Int.negSucc 138735118594, Int.ofNat 170794172143, Int.negSucc 133834383873, Int.ofNat 102510997532, Int.negSucc 87320443503, Int.ofNat 22016255676, Int.negSucc 25991497342, Int.negSucc 23391507392,
    Int.ofNat 18089998706, Int.negSucc 23708594247, Int.ofNat 27843457241, Int.negSucc 8236607222, Int.ofNat 12736373096, Int.negSucc 2126938838, Int.negSucc 944341806, Int.negSucc 1540200765,
    Int.negSucc 1029228413, Int.ofNat 351764487, Int.ofNat 100062939, Int.ofNat 72966642, Int.ofNat 6144102, Int.ofNat 293877, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8644680368, Int.ofNat 49702773419, Int.negSucc 8427402627, Int.ofNat 35089626332, Int.ofNat 16990262909, Int.ofNat 7253687223, Int.ofNat 54995676547, Int.negSucc 30296339100,
    Int.ofNat 97849454452, Int.negSucc 71006435174, Int.ofNat 133795439330, Int.negSucc 105183437032, Int.ofNat 149271507318, Int.negSucc 121936369623, Int.ofNat 134619226899, Int.negSucc 113590879279,
    Int.ofNat 91555076681, Int.negSucc 80996263299, Int.ofNat 36626189705, Int.negSucc 35893888939, Int.negSucc 6008892644, Int.ofNat 3356272203, Int.negSucc 21319039970, Int.ofNat 22061883479,
    Int.negSucc 15125622665, Int.ofNat 18870960186, Int.negSucc 5421513559, Int.ofNat 6310170030, Int.negSucc 1772919750, Int.negSucc 953607764, Int.negSucc 768556734, Int.negSucc 592574427,
    Int.ofNat 252367817, Int.ofNat 67842731, Int.ofNat 49225669, Int.ofNat 4253609, Int.ofNat 209105, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 40429854461, Int.ofNat 110088045166, Int.negSucc 83400981453, Int.ofNat 113638630159, Int.negSucc 90106833012, Int.ofNat 118474500189, Int.negSucc 98277849589, Int.ofNat 120446181269,
    Int.negSucc 103738177310, Int.ofNat 114579682261, Int.negSucc 101725098136, Int.ofNat 97096793906, Int.negSucc 88601137324, Int.ofNat 68071137250, Int.negSucc 64081853620, Int.ofNat 33249231422,
    Int.negSucc 32802616660, Int.ofNat 2776400216, Int.negSucc 3538635723, Int.negSucc 14174491004, Int.ofNat 14729975469, Int.negSucc 15894585321, Int.ofNat 18221765672, Int.negSucc 9388998701,
    Int.ofNat 11176331572, Int.negSucc 3524047307, Int.ofNat 2721876928, Int.negSucc 1209685812, Int.negSucc 753499951, Int.negSucc 326012050, Int.negSucc 318550688, Int.ofNat 172317837,
    Int.ofNat 43949471, Int.ofNat 31661708, Int.ofNat 2808987, Int.ofNat 142033, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 43536908434, Int.negSucc 84984670719, Int.ofNat 85663099699, Int.negSucc 83380417874, Int.ofNat 81065540795, Int.negSucc 79359088492, Int.ofNat 72412192759, Int.negSucc 71638820417,
    Int.ofNat 58983898521, Int.negSucc 59151635591, Int.ofNat 41136131049, Int.negSucc 41949807666, Int.ofNat 21074857085, Int.negSucc 21973136060, Int.ofNat 2793440553, Int.negSucc 3070908687,
    Int.negSucc 9386176691, Int.ofNat 10238500798, Int.negSucc 13284767778, Int.ofNat 15065921228, Int.negSucc 10567142583, Int.ofNat 12168885573, Int.negSucc 5646490387, Int.ofNat 5826752728,
    Int.negSucc 2173855004, Int.ofNat 947516340, Int.negSucc 703776665, Int.negSucc 511866067, Int.negSucc 100251558, Int.negSucc 158700490, Int.ofNat 111826068, Int.ofNat 27183909,
    Int.ofNat 19406102, Int.ofNat 1768621, Int.ofNat 92059, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20753837619, Int.ofNat 33909318055, Int.negSucc 40086154647, Int.ofNat 30882569890, Int.negSucc 35818886354, Int.ofNat 25018341401, Int.negSucc 28795436911, Int.ofNat 16856482861,
    Int.negSucc 19449679739, Int.ofNat 7493077426, Int.negSucc 8835227337, Int.negSucc 1385823735, Int.ofNat 1293884901, Int.negSucc 7867054499, Int.ofNat 8826737675, Int.negSucc 10597390656,
    Int.ofNat 12116640355, Int.negSucc 9607359708, Int.ofNat 10943625565, Int.negSucc 6450714134, Int.ofNat 6907979200, Int.negSucc 3241479676, Int.ofNat 2654712326, Int.negSucc 1235854757,
    Int.ofNat 198049698, Int.negSucc 348678095, Int.negSucc 309148072, Int.negSucc 2635599, Int.negSucc 72394911, Int.ofNat 68891116, Int.ofNat 16041232, Int.ofNat 11328220,
    Int.ofNat 1061173, Int.ofNat 56909, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r2_e0_M : List (List Int) := bx_LHA_2_r2_e0_p0 ++ bx_LHA_2_r2_e0_p1 ++ bx_LHA_2_r2_e0_p2 ++ bx_LHA_2_r2_e0_p3 ++ bx_LHA_2_r2_e0_p4 ++ bx_LHA_2_r2_e0_p5 ++ bx_LHA_2_r2_e0_p6
private def bx_LHA_2_r2_e0 : List (List Int) × Nat := (bx_LHA_2_r2_e0_M, 358395004602)
private def bx_LHA_2_r2 : List (List (List Int) × Nat) := [bx_LHA_2_r2_e0]

private def bx_LHA_2_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 9437059282610584072, Int.negSucc 21976444151683671287, Int.ofNat 24904179955224824124, Int.negSucc 17271887569444146994, Int.negSucc 717343172790696132, Int.ofNat 16837204574466802205, Int.negSucc 19781133532470542161, Int.ofNat 10113886836366699153,
    Int.ofNat 2364717431738462155, Int.negSucc 9125655336807602577, Int.ofNat 8916846678645025228, Int.negSucc 5449377038346251637, Int.ofNat 2314664734116082876, Int.negSucc 694447334589239323, Int.ofNat 153538614944856142, Int.negSucc 33881569295907915,
    Int.ofNat 9687351242680966, Int.negSucc 566338039899133, Int.negSucc 1759212804954098, Int.ofNat 482038628447031, Int.ofNat 581939189796454, Int.negSucc 342672982110555, Int.negSucc 177081284487160, Int.ofNat 196838247777365,
    Int.ofNat 37009271890190, Int.negSucc 104448438294512, Int.ofNat 7801069197572, Int.ofNat 53260334709216, Int.negSucc 17748303747574, Int.negSucc 24890867824114, Int.ofNat 16235838881585, Int.ofNat 9946717020099,
    Int.negSucc 12271406664669, Int.negSucc 3576396480695, Int.ofNat 9103306308243, Int.ofNat 465429129174, Int.negSucc 6941406031947, Int.ofNat 2256351231747, Int.ofNat 4612111711017, Int.negSucc 3695704857484,
    Int.negSucc 1886257395430, Int.ofNat 2930951867273, Int.negSucc 196083639458, Int.negSucc 1059399373184, Int.ofNat 880329249853, Int.negSucc 315072410486, Int.negSucc 505891050484, Int.ofNat 598899226272,
    Int.negSucc 18165651944, Int.negSucc 238291384977, Int.ofNat 131052121271, Int.negSucc 44076637316, Int.negSucc 5297513881, Int.ofNat 38970296576, Int.negSucc 27732717787, Int.ofNat 8389081194,
    Int.negSucc 2061029091, Int.negSucc 1655527944, Int.ofNat 2499934809, Int.negSucc 1392199001, Int.ofNat 807088466, Int.negSucc 354361343, Int.ofNat 127171802, Int.negSucc 45245893,
    Int.ofNat 13208218, Int.negSucc 3171354, Int.ofNat 969603, Int.negSucc 122043, Int.ofNat 49681, Int.negSucc 2199, Int.ofNat 1726, Int.ofNat 4,
    Int.ofNat 39, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21976444151683671287, Int.ofNat 48052919227422111824, Int.negSucc 49324815064038555275, Int.ofNat 30542543182745617692, Int.ofNat 5712219538198028752, Int.negSucc 35689209950463455886, Int.ofNat 39080417447639301670, Int.negSucc 18664003697240810848,
    Int.negSucc 5948401825481134763, Int.ofNat 18634863475376566979, Int.negSucc 17659107524888542559, Int.ofNat 10599352502253391359, Int.negSucc 4429061673587638136, Int.ofNat 1304046411048172334, Int.negSucc 282731262910295390, Int.ofNat 62755096522939660,
    Int.negSucc 18292079613374635, Int.ofNat 787521034010369, Int.ofNat 3549539177586329, Int.negSucc 902211367816566, Int.negSucc 1186145099920305, Int.ofNat 667790640668583, Int.ofNat 366421925993079, Int.negSucc 389727759895507,
    Int.negSucc 79238567032114, Int.ofNat 207762250326309, Int.negSucc 11829800328874, Int.negSucc 106271823368200, Int.ofNat 33466423499930, Int.ofNat 51328692408206, Int.negSucc 32356685009762, Int.negSucc 21426829948905,
    Int.ofNat 24813505673882, Int.ofNat 6536055206027, Int.negSucc 18660813492128, Int.ofNat 380038020362, Int.ofNat 14161295482932, Int.negSucc 4445665393919, Int.negSucc 8126502537194, Int.ofNat 6522823437707,
    Int.ofNat 1320899933808, Int.negSucc 5720994974688, Int.ofNat 2801065678936, Int.ofNat 2916453146394, Int.negSucc 3112962084068, Int.negSucc 339246599091, Int.ofNat 1389714931930, Int.negSucc 600269227250,
    Int.ofNat 88703530678, Int.ofNat 259703558371, Int.negSucc 370168539491, Int.ofNat 120546374711, Int.ofNat 63857088605, Int.negSucc 65184142291, Int.ofNat 45134316994, Int.negSucc 25573491323,
    Int.ofNat 1864118887, Int.ofNat 4406880065, Int.negSucc 3879872944, Int.ofNat 3217215803, Int.negSucc 1539679728, Int.ofNat 676377609, Int.negSucc 271312069, Int.ofNat 84810854,
    Int.negSucc 25441184, Int.ofNat 7378795, Int.negSucc 1322860, Int.ofNat 453080, Int.negSucc 36057, Int.ofNat 19125, Int.negSucc 316, Int.ofNat 540,
    Int.ofNat 8, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24904179955224824124, Int.negSucc 49324815064038555275, Int.ofNat 41053171888111401182, Int.negSucc 16198096938142765980, Int.negSucc 17992624628883660659, Int.ofNat 40348048730821858994, Int.negSucc 36724732689403976816, Int.ofNat 13795085205144764531,
    Int.ofNat 9391793260054096539, Int.negSucc 19552500195771583799, Int.ofNat 17030142259977732895, Int.negSucc 9696022635665148326, Int.ofNat 3854720627298397500, Int.negSucc 1069946176049452282, Int.ofNat 218413564566481379, Int.negSucc 50133859705354446,
    Int.ofNat 15501729017303851, Int.ofNat 152125025552377, Int.negSucc 3612299632231915, Int.ofNat 714830715972660, Int.ofNat 1242378480017165, Int.negSucc 611414201082378, Int.negSucc 402231587181778, Int.ofNat 374299952379721,
    Int.ofNat 98913960872956, Int.negSucc 206200525920895, Int.ofNat 3523904791510, Int.ofNat 108198307338017, Int.negSucc 29868017645991, Int.negSucc 52051498010632, Int.ofNat 30046493684600, Int.ofNat 21737633739671,
    Int.negSucc 23668973168246, Int.negSucc 8470196572482, Int.ofNat 18025553287496, Int.ofNat 1868632800493, Int.negSucc 14016859380958, Int.ofNat 3910329544031, Int.ofNat 9512867864971, Int.negSucc 7149168625968,
    Int.negSucc 4078610251170, Int.ofNat 5898005338086, Int.negSucc 186513752225, Int.negSucc 2256334275740, Int.ofNat 1686665323672, Int.negSucc 530085331728, Int.negSucc 1017456505928, Int.ofNat 1170117358901,
    Int.negSucc 18415204189, Int.negSucc 485947506080, Int.ofNat 259321098869, Int.negSucc 79642968200, Int.negSucc 14166768474, Int.ofNat 77587333310, Int.negSucc 54731905001, Int.ofNat 15991431513,
    Int.negSucc 3586694408, Int.negSucc 3411827675, Int.ofNat 4979358166, Int.negSucc 2744733711, Int.ofNat 1571829629, Int.negSucc 687929774, Int.ofNat 244802206, Int.negSucc 86589075,
    Int.ofNat 25206562, Int.negSucc 5971658, Int.ofNat 1834271, Int.negSucc 224881, Int.ofNat 92981, Int.negSucc 3881, Int.ofNat 3188, Int.ofNat 13,
    Int.ofNat 72, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17271887569444146994, Int.ofNat 30542543182745617692, Int.negSucc 16198096938142765980, Int.negSucc 8821321161917756868, Int.ofNat 33985292372680341239, Int.negSucc 43182053174671582349, Int.ofNat 30229429605746936849, Int.negSucc 5487853425967075603,
    Int.negSucc 14285298175710221845, Int.ofNat 20332274364248486169, Int.negSucc 15687812012867255465, Int.ofNat 8203821296311694014, Int.negSucc 2991382263651688795, Int.ofNat 744614555243262162, Int.negSucc 137043789146852842, Int.ofNat 35700185116382656,
    Int.negSucc 12006331522011282, Int.negSucc 1461188218876191, Int.ofNat 3612062032077472, Int.negSucc 391192619158768, Int.negSucc 1318769591625809, Int.ofNat 511161110459160, Int.ofNat 456032303580542, Int.negSucc 346149886151617,
    Int.negSucc 127613606890498, Int.ofNat 200131045839794, Int.ofNat 12354725306426, Int.negSucc 108745299104311, Int.ofNat 22020008832169, Int.ofNat 55460727672385, Int.negSucc 27437409559742, Int.negSucc 24892343939411,
    Int.ofNat 22925516279373, Int.ofNat 9062996203345, Int.negSucc 18052647058424, Int.negSucc 1450956989263, Int.ofNat 14274723079795, Int.negSucc 3173788245491, Int.negSucc 8708581388246, Int.ofNat 5825824559956,
    Int.ofNat 1973258632011, Int.negSucc 5531136608886, Int.ofNat 2412763792563, Int.ofNat 3003577754575, Int.negSucc 3034496222977, Int.negSucc 459429791518, Int.ofNat 1463636788045, Int.negSucc 557756831432,
    Int.ofNat 19700827970, Int.ofNat 271039734006, Int.negSucc 353916357975, Int.ofNat 109821360305, Int.ofNat 69904407894, Int.negSucc 66714902159, Int.ofNat 42852987298, Int.negSucc 23713665484,
    Int.ofNat 1171145344, Int.ofNat 4707443313, Int.negSucc 3856869703, Int.ofNat 3101706361, Int.negSucc 1471119597, Int.ofNat 632868513, Int.negSucc 251913982, Int.ofNat 77839563,
    Int.negSucc 22921889, Int.ofNat 6659647, Int.negSucc 1148716, Int.ofNat 401102, Int.negSucc 29557, Int.ofNat 16522, Int.negSucc 205, Int.ofNat 452,
    Int.ofNat 8, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 717343172790696132, Int.ofNat 5712219538198028752, Int.negSucc 17992624628883660659, Int.ofNat 33985292372680341239, Int.negSucc 43763173638449029769, Int.ofNat 38094531070661816360, Int.negSucc 17877632815051723443, Int.negSucc 5282655272622589195,
    Int.ofNat 19074341181384932204, Int.negSucc 20020004808157261672, Int.ofNat 13391606339596695249, Int.negSucc 6233359976788175598, Int.ofNat 1989918942031289537, Int.negSucc 411252681932951677, Int.ofNat 66503342396435771, Int.negSucc 25126368180386134,
    Int.ofNat 8533971516942817, Int.ofNat 2908312123332745, Int.negSucc 3433967032279011, Int.negSucc 63721645664699, Int.ofNat 1377731539459855, Int.negSucc 357871073195756, Int.negSucc 519137632174157, Int.ofNat 298172224926977,
    Int.ofNat 167199077371882, Int.negSucc 189404326057264, Int.negSucc 32115673471270, Int.ofNat 109272227729767, Int.negSucc 12274514777059, Int.negSucc 57167782671864, Int.ofNat 22011186523421, Int.ofNat 26611465272488,
    Int.negSucc 20485660029863, Int.negSucc 12195484148645, Int.ofNat 17097851535207, Int.ofNat 4639550240912, Int.negSucc 14160428652310, Int.ofNat 2046818370946, Int.ofNat 10223363612770, Int.negSucc 6327488624409,
    Int.negSucc 4930382338833, Int.ofNat 5930164252272, Int.ofNat 423108702307, Int.negSucc 2636375672173, Int.ofNat 1450551172802, Int.negSucc 230209797660, Int.negSucc 1023869138965, Int.ofNat 1077951233790,
    Int.ofNat 33384581150, Int.negSucc 508822027668, Int.ofNat 249647996447, Int.negSucc 54712334913, Int.negSucc 24351552847, Int.ofNat 76056120824, Int.negSucc 52342947408, Int.ofNat 13717876498,
    Int.negSucc 2064135008, Int.negSucc 3676460046, Int.ofNat 4896302806, Int.negSucc 2623424384, Int.ofNat 1448387737, Int.negSucc 627968842, Int.ofNat 217945966, Int.negSucc 75684689,
    Int.ofNat 21870003, Int.negSucc 4966742, Int.ofNat 1549792, Int.negSucc 174770, Int.ofNat 76014, Int.negSucc 2605, Int.ofNat 2499, Int.ofNat 22,
    Int.ofNat 53, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16837204574466802205, Int.negSucc 35689209950463455886, Int.ofNat 40348048730821858994, Int.negSucc 43182053174671582349, Int.ofNat 38094531070661816360, Int.negSucc 22473620515953737288, Int.ofNat 1311305376890666479, Int.ofNat 15627560286282441909,
    Int.negSucc 21653972943477558084, Int.ofNat 17806614434564825300, Int.negSucc 10173154080319621036, Int.ofNat 4057753151742455573, Int.negSucc 1050679832033280821, Int.ofNat 152794370740230234, Int.negSucc 26721985217548401, Int.ofNat 20241686215184536,
    Int.negSucc 4997661446081562, Int.negSucc 4277173759869562, Int.ofNat 2951610083411373, Int.ofNat 621796553838887, Int.negSucc 1377599477132020, Int.ofNat 149852696814586, Int.ofNat 575312903239221, Int.negSucc 226786980143610,
    Int.negSucc 208876365387872, Int.ofNat 168240685704889, Int.ofNat 58304964350585, Int.negSucc 105805868186650, Int.negSucc 1757135510920, Int.ofNat 60189789920727, Int.negSucc 16266843167162, Int.negSucc 30375808010802,
    Int.ofNat 18074647601731, Int.ofNat 13618573362748, Int.negSucc 16072054777299, Int.negSucc 5023331867836, Int.ofNat 13986641760910, Int.negSucc 537702595212, Int.negSucc 9590087387758, Int.ofNat 4271594205945,
    Int.ofNat 3199023919679, Int.negSucc 5008844799994, Int.ofNat 1596902847378, Int.ofNat 3099153798342, Int.negSucc 2815753870748, Int.negSucc 679378263675, Int.ofNat 1577389921214, Int.negSucc 467777791422,
    Int.negSucc 112530277150, Int.ofNat 288693890357, Int.negSucc 317587582555, Int.ofNat 88331199576, Int.ofNat 79963519874, Int.negSucc 68827460240, Int.ofNat 38235339570, Int.negSucc 20057024582,
    Int.negSucc 71307265, Int.ofNat 5195895090, Int.negSucc 3784246554, Int.ofNat 2867949407, Int.negSucc 1338089228, Int.ofNat 552183807, Int.negSucc 216282747, Int.ofNat 65390296,
    Int.negSucc 18502018, Int.ofNat 5409173, Int.negSucc 858293, Int.ofNat 313115, Int.negSucc 19430, Int.ofNat 12260, Int.negSucc 55, Int.ofNat 315,
    Int.ofNat 7, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19781133532470542161, Int.ofNat 39080417447639301670, Int.negSucc 36724732689403976816, Int.ofNat 30229429605746936849, Int.negSucc 17877632815051723443, Int.ofNat 1311305376890666479, Int.ofNat 13873351186811759221, Int.negSucc 21686425501457035312,
    Int.ofNat 20436250024061421823, Int.negSucc 13641772106402852201, Int.ofNat 6517175698185510386, Int.negSucc 2086780773021657319, Int.ofNat 362852783280362312, Int.negSucc 17422740849977670, Int.ofNat 19163097923205164, Int.negSucc 17884926923230521,
    Int.ofNat 871827774738411, Int.ofNat 5246333161418903, Int.negSucc 2073141945137775, Int.negSucc 1202987319491908, Int.ofNat 1259745575203780, Int.ofNat 107108064987872, Int.negSucc 604737558755566, Int.ofNat 127696296964565,
    Int.ofNat 249496507756986, Int.negSucc 135968060109573, Int.negSucc 84816933835028, Int.ofNat 98149616644303, Int.ofNat 17367567027829, Int.negSucc 59669456405699, Int.ofNat 6916920201499, Int.ofNat 32150415396503,
    Int.negSucc 13611537940245, Int.negSucc 17369226933347, Int.ofNat 14356394883650, Int.ofNat 8933649746371, Int.negSucc 13537424586668, Int.negSucc 1139226108602, Int.ofNat 10856165823448, Int.negSucc 4687858969610,
    Int.negSucc 6090437214576, Int.ofNat 5734783633699, Int.ofNat 1388346630681, Int.negSucc 3149475290560, Int.ofNat 1021172529391, Int.ofNat 257917290335, Int.negSucc 1000869087634, Int.ofNat 898172489283,
    Int.ofNat 112183714669, Int.negSucc 529746242505, Int.ofNat 229611727369, Int.negSucc 15736736636, Int.negSucc 39462962445, Int.ofNat 72119500040, Int.negSucc 47827166329, Int.ofNat 10235454058,
    Int.ofNat 190589962, Int.negSucc 4002156475, Int.ofNat 4695617834, Int.negSucc 2416122916, Int.ofNat 1255407270, Int.negSucc 536017491, Int.ofNat 178688425, Int.negSucc 59987806,
    Int.ofNat 17183978, Int.negSucc 3609533, Int.ofNat 1163727, Int.negSucc 112168, Int.ofNat 53892, Int.negSucc 1201, Int.ofNat 1646, Int.ofNat 27,
    Int.ofNat 32, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10113886836366699153, Int.negSucc 18664003697240810848, Int.ofNat 13795085205144764531, Int.negSucc 5487853425967075603, Int.negSucc 5282655272622589195, Int.ofNat 15627560286282441909, Int.negSucc 21686425501457035312, Int.ofNat 21252902146782152711,
    Int.negSucc 15620482897186920751, Int.ofNat 8527231550647551008, Int.negSucc 3240159280290904107, Int.ofNat 700849743612374806, Int.negSucc 16000815947440997, Int.negSucc 5831637886149987, Int.negSucc 26920064963228195, Int.ofNat 12925178155797834,
    Int.ofNat 3676561085661971, Int.negSucc 5316574837472922, Int.ofNat 801836589774436, Int.ofNat 1674287349736220, Int.negSucc 984570861788086, Int.negSucc 382856770030940, Int.ofNat 580927875596501, Int.negSucc 3943310618596,
    Int.negSucc 274792454656407, Int.ofNat 88005459722805, Int.ofNat 112332120524556, Int.negSucc 83098201328237, Int.negSucc 35575508307349, Int.ofNat 58027587129072, Int.ofNat 2097131193278, Int.negSucc 34349057973721,
    Int.ofNat 8789714664884, Int.ofNat 18703652058001, Int.negSucc 11430370657349, Int.negSucc 9805129491320, Int.ofNat 12307829118415, Int.ofNat 3418014768590, Int.negSucc 10150397839496, Int.ofNat 1664424507788,
    Int.ofNat 4762420310176, Int.negSucc 3914388627517, Int.ofNat 327723001055, Int.ofNat 3047920202813, Int.negSucc 2351109427899, Int.negSucc 948983812612, Int.ofNat 1660901468903, Int.negSucc 325685944319,
    Int.negSucc 291020118624, Int.ofNat 303072830687, Int.negSucc 255906441851, Int.ofNat 56675353716, Int.ofNat 90100777952, Int.negSucc 69774351245, Int.ofNat 31359334461, Int.negSucc 14818723895,
    Int.negSucc 1596765537, Int.ofNat 5670108550, Int.negSucc 3620174117, Int.ofNat 2518097485, Int.negSucc 1150078685, Int.ofNat 446277035, Int.negSucc 170215358, Int.ofNat 50008920,
    Int.negSucc 13216555, Int.ofNat 3930380, Int.negSucc 540351, Int.ofNat 213727, Int.negSucc 9639, Int.ofNat 7717, Int.ofNat 49, Int.ofNat 178,
    Int.ofNat 5, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 2364717431738462155, Int.negSucc 5948401825481134763, Int.ofNat 9391793260054096539, Int.negSucc 14285298175710221845, Int.ofNat 19074341181384932204, Int.negSucc 21653972943477558084, Int.ofNat 20436250024061421823, Int.negSucc 15620482897186920751,
    Int.ofNat 9301288252443645333, Int.negSucc 4012631515483728144, Int.ofNat 1038708433260887044, Int.negSucc 35043568439453522, Int.negSucc 49378022593777150, Int.negSucc 23302336473863084, Int.ofNat 28541505944179075, Int.negSucc 3606501433748443,
    Int.negSucc 7108939159817544, Int.ofNat 4062623074876977, Int.ofNat 645526683221336, Int.negSucc 1861137433225469, Int.ofNat 539745133285273, Int.ofNat 628940977449401, Int.negSucc 484174185306184, Int.negSucc 132740325286319,
    Int.ofNat 276314899106562, Int.negSucc 27573179058903, Int.negSucc 130883304118001, Int.ofNat 59803194354549, Int.ofNat 52649014142156, Int.negSucc 50576060664168, Int.negSucc 14637630322485, Int.ofNat 33661643922350,
    Int.negSucc 2006257620806, Int.negSucc 21658335941094, Int.ofNat 8486939858790, Int.ofNat 13681289701523, Int.negSucc 10966257647241, Int.negSucc 5388079857396, Int.ofNat 10533136038564, Int.negSucc 2011199301720,
    Int.negSucc 7066729513254, Int.ofNat 4977640190678, Int.ofNat 2548731435736, Int.negSucc 3585564290622, Int.ofNat 385301436028, Int.ofNat 882007874283, Int.negSucc 906019412024, Int.ofNat 607460763481,
    Int.ofNat 203877702691, Int.negSucc 524730002966, Int.ofNat 195116080593, Int.ofNat 31754450395, Int.negSucc 56485038113, Int.ofNat 64361196183, Int.negSucc 40703288709, Int.ofNat 6041041331,
    Int.ofNat 2751694018, Int.negSucc 4250645248, Int.ofNat 4315202705, Int.negSucc 2123060746, Int.ofNat 1013694884, Int.negSucc 423574158, Int.ofNat 133948477, Int.negSucc 42543494,
    Int.ofNat 12144137, Int.negSucc 2244403, Int.ofNat 769536, Int.negSucc 56720, Int.ofNat 32685, Int.negSucc 218, Int.ofNat 892, Int.ofNat 22,
    Int.ofNat 15, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9125655336807602577, Int.ofNat 18634863475376566979, Int.negSucc 19552500195771583799, Int.ofNat 20332274364248486169, Int.negSucc 20020004808157261672, Int.ofNat 17806614434564825300, Int.negSucc 13641772106402852201, Int.ofNat 8527231550647551008,
    Int.negSucc 4012631515483728144, Int.ofNat 1182716155818432529, Int.negSucc 58088922655484409, Int.negSucc 90485860645562790, Int.negSucc 8173327970380705, Int.ofNat 42118841214130767, Int.negSucc 15665302083162686, Int.negSucc 6088392566333696,
    Int.ofNat 7511123339974682, Int.negSucc 1667414440748743, Int.negSucc 1830945858271095, Int.ofNat 1629747749763141, Int.ofNat 11460502481861, Int.negSucc 772921272351495, Int.ofNat 303952856419875, Int.ofNat 260574631785836,
    Int.negSucc 239736739247268, Int.negSucc 42297965309054, Int.ofNat 139217158497926, Int.negSucc 28718255177079, Int.negSucc 67112438312697, Int.ofNat 39465754173309, Int.ofNat 24560519083016, Int.negSucc 31089348889416,
    Int.negSucc 5040280300976, Int.ofNat 21247457507601, Int.negSucc 3115164623792, Int.negSucc 14251574635556, Int.ofNat 8070191438655, Int.ofNat 8066532322278, Int.negSucc 9439475617248, Int.negSucc 1945804323354,
    Int.ofNat 6160188208655, Int.negSucc 2038201125275, Int.negSucc 1303363566811, Int.ofNat 2645421598216, Int.negSucc 1538823579734, Int.negSucc 1178551963376, Int.ofNat 1613154145285, Int.negSucc 136767286495,
    Int.negSucc 479718579698, Int.ofNat 301642361773, Int.negSucc 166868929313, Int.ofNat 17208511565, Int.ofNat 95117200381, Int.negSucc 67392200392, Int.ofNat 22719311520, Int.negSucc 8497999135,
    Int.negSucc 3067006477, Int.ofNat 5889548366, Int.negSucc 3326714186, Int.ofNat 2070435408, Int.negSucc 923480474, Int.ofNat 330900457, Int.negSucc 121050111, Int.ofNat 34541702,
    Int.negSucc 8179168, Int.ofNat 2530429, Int.negSucc 275177, Int.ofNat 125745, Int.negSucc 2992, Int.ofNat 4031, Int.ofNat 77, Int.ofNat 79,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8916846678645025228, Int.negSucc 17659107524888542559, Int.ofNat 17030142259977732895, Int.negSucc 15687812012867255465, Int.ofNat 13391606339596695249, Int.negSucc 10173154080319621036, Int.ofNat 6517175698185510386, Int.negSucc 3240159280290904107,
    Int.ofNat 1038708433260887044, Int.negSucc 58088922655484409, Int.negSucc 107173381556708743, Int.ofNat 5796463575631326, Int.ofNat 50075503800993017, Int.negSucc 28489087782712148, Int.negSucc 2448858628976650, Int.ofNat 10299353820133977,
    Int.negSucc 4622138964176008, Int.negSucc 883178265370787, Int.ofNat 2294107778477278, Int.negSucc 988418630763542, Int.negSucc 541455926666313, Int.ofNat 754294843422836, Int.negSucc 61380406340911, Int.negSucc 345488427938680,
    Int.ofNat 162737675195978, Int.ofNat 108850224129366, Int.negSucc 126182635226164, Int.negSucc 8973337915658, Int.ofNat 74565302861924, Int.negSucc 22125832506877, Int.negSucc 35804161241303, Int.ofNat 25067863456029,
    Int.ofNat 12713469178354, Int.negSucc 21133304392771, Int.negSucc 909862767339, Int.ofNat 16557524117581, Int.negSucc 5386730907782, Int.negSucc 9647188060184, Int.ofNat 8161793148809, Int.ofNat 1588723119642,
    Int.negSucc 7087518793687, Int.ofNat 3339299557039, Int.ofNat 3552364876484, Int.negSucc 3634846618908, Int.negSucc 396874974297, Int.ofNat 1512403419287, Int.negSucc 702191975243, Int.ofNat 206697901250,
    Int.ofNat 286079511741, Int.negSucc 467267822283, Int.ofNat 143917987556, Int.ofNat 77987296812, Int.negSucc 71127469028, Int.ofNat 52067215056, Int.negSucc 30887588500, Int.ofNat 1821462022,
    Int.ofNat 5063978437, Int.negSucc 4291651728, Int.ofNat 3722581729, Int.negSucc 1756465773, Int.ofNat 752764642, Int.negSucc 305182793, Int.ofNat 90928658, Int.negSucc 26419074,
    Int.ofNat 7642552, Int.negSucc 1150004, Int.ofNat 441625, Int.negSucc 20158, Int.ofNat 16576, Int.ofNat 181, Int.ofNat 384, Int.ofNat 13,
    Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5449377038346251637, Int.ofNat 10599352502253391359, Int.negSucc 9696022635665148326, Int.ofNat 8203821296311694014, Int.negSucc 6233359976788175598, Int.ofNat 4057753151742455573, Int.negSucc 2086780773021657319, Int.ofNat 700849743612374806,
    Int.negSucc 35043568439453522, Int.negSucc 90485860645562790, Int.ofNat 5796463575631326, Int.ofNat 52467671497802446, Int.negSucc 36744620769000267, Int.ofNat 1715485498769484, Int.ofNat 12040727633155974, Int.negSucc 7537246123133268,
    Int.ofNat 522040786534204, Int.ofNat 2400965996106131, Int.negSucc 1889412727933737, Int.ofNat 137345799687566, Int.ofNat 882817239575051, Int.negSucc 544313881720352, Int.negSucc 195948630562632, Int.ofNat 358017275932310,
    Int.negSucc 50428967552248, Int.negSucc 157866089477911, Int.ofNat 93900403865224, Int.ofNat 45632833003694, Int.negSucc 71809757809561, Int.ofNat 1407318275644, Int.ofNat 40291751070652, Int.negSucc 15438500366946,
    Int.negSucc 19478145253727, Int.ofNat 17119175099814, Int.ofNat 7970373173370, Int.negSucc 15530679818539, Int.ofNat 791104722608, Int.ofNat 11728295580816, Int.negSucc 6482656885715, Int.negSucc 5855884308609,
    Int.ofNat 6597832318005, Int.ofNat 556892452815, Int.negSucc 2963874561085, Int.ofNat 1726993725941, Int.negSucc 368994025598, Int.negSucc 1246400185809, Int.ofNat 1329305119625, Int.ofNat 73503242649,
    Int.negSucc 620128105435, Int.ofNat 272629805817, Int.negSucc 57817905493, Int.negSucc 24957264235, Int.ofNat 90132569274, Int.negSucc 59799770104, Int.ofNat 13414542440, Int.negSucc 1961350601,
    Int.negSucc 4158633932, Int.ofNat 5654215610, Int.negSucc 2889613159, Int.ofNat 1567076579, Int.negSucc 681599977, Int.ofNat 222402755, Int.negSucc 76088221, Int.ofNat 21321685,
    Int.negSucc 4230876, Int.ofNat 1422594, Int.negSucc 103988, Int.ofNat 62304, Int.negSucc 0, Int.ofNat 1684, Int.ofNat 53, Int.ofNat 26,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2314664734116082876, Int.negSucc 4429061673587638136, Int.ofNat 3854720627298397500, Int.negSucc 2991382263651688795, Int.ofNat 1989918942031289537, Int.negSucc 1050679832033280821, Int.ofNat 362852783280362312, Int.negSucc 16000815947440997,
    Int.negSucc 49378022593777150, Int.negSucc 8173327970380705, Int.ofNat 50075503800993017, Int.negSucc 36744620769000267, Int.ofNat 3552666635212801, Int.ofNat 12790822403727748, Int.negSucc 9718862046185956, Int.ofNat 1852316799278012,
    Int.ofNat 2210381867801078, Int.negSucc 2443530539438278, Int.ofNat 910784325110378, Int.ofNat 616556613583650, Int.negSucc 916368751440668, Int.ofNat 189227006684049, Int.ofNat 389785172485419, Int.negSucc 275892067368497,
    Int.negSucc 73708867283706, Int.ofNat 172355147553055, Int.negSucc 40086937253177, Int.negSucc 76484885264645, Int.ofNat 57190993504476, Int.ofNat 20395429482169, Int.negSucc 41980961410253, Int.ofNat 3859190566733,
    Int.ofNat 23905170120054, Int.negSucc 11983798250405, Int.negSucc 11473051123277, Int.ofNat 14301182604485, Int.ofNat 2942400464243, Int.negSucc 11809657727523, Int.ofNat 3071635812396, Int.ofNat 5278091869409,
    Int.negSucc 5324005184295, Int.ofNat 773963565088, Int.ofNat 3858819971827, Int.negSucc 2971039970296, Int.negSucc 1140223452235, Int.ofNat 1927543210342, Int.negSucc 386562894524, Int.negSucc 249552428019,
    Int.ofNat 331712682467, Int.negSucc 341034920256, Int.ofNat 78448832144, Int.ofNat 109898183527, Int.negSucc 78497999116, Int.ofNat 36144605713, Int.negSucc 19105688231, Int.negSucc 1693173252,
    Int.ofNat 6559893229, Int.negSucc 4046752983, Int.ofNat 2947434671, Int.negSucc 1344802298, Int.ofNat 506241107, Int.negSucc 195992149, Int.ofNat 55252984, Int.negSucc 13872554,
    Int.ofNat 4222396, Int.negSucc 451608, Int.ofNat 214910, Int.negSucc 3085, Int.ofNat 6770, Int.ofNat 190, Int.ofNat 123, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 694447334589239323, Int.ofNat 1304046411048172334, Int.negSucc 1069946176049452282, Int.ofNat 744614555243262162, Int.negSucc 411252681932951677, Int.ofNat 152794370740230234, Int.negSucc 17422740849977670, Int.negSucc 5831637886149987,
    Int.negSucc 23302336473863084, Int.ofNat 42118841214130767, Int.negSucc 28489087782712148, Int.ofNat 1715485498769484, Int.ofNat 12790822403727748, Int.negSucc 10535156360983215, Int.ofNat 2664865686484771, Int.ofNat 2006149008056359,
    Int.negSucc 2699844717503014, Int.ofNat 1483603024795049, Int.ofNat 150645374080882, Int.negSucc 1016645617081515, Int.ofNat 626419475435290, Int.ofNat 202059789094555, Int.negSucc 449649943682203, Int.ofNat 116194298661461,
    Int.ofNat 173694639908527, Int.negSucc 141727563063257, Int.negSucc 20948842050637, Int.ofNat 88867468895984, Int.negSucc 30289622918069, Int.negSucc 39629352723554, Int.ofNat 33677255504478, Int.ofNat 10065808612527,
    Int.negSucc 25419266060154, Int.ofNat 4254367374966, Int.ofNat 17247425239802, Int.negSucc 10588239274246, Int.negSucc 7912508721394, Int.ofNat 11770209747785, Int.negSucc 1086525434051, Int.negSucc 8439158461437,
    Int.ofNat 5246593826709, Int.ofNat 3244548596070, Int.negSucc 4033875571194, Int.ofNat 331911840156, Int.ofNat 966983205484, Int.negSucc 1045424037086, Int.ofNat 761367127009, Int.ofNat 256892751669,
    Int.negSucc 642998728494, Int.ofNat 210606005738, Int.ofNat 50406039414, Int.negSucc 61885930414, Int.ofNat 73112512856, Int.negSucc 46352454431, Int.ofNat 5006147114, Int.ofNat 3638412626,
    Int.negSucc 4662972446, Int.ofNat 4893698019, Int.negSucc 2330588879, Int.ofNat 1070562634, Int.negSucc 451837947, Int.ofNat 133683780, Int.negSucc 40839267, Int.ofNat 11601573,
    Int.negSucc 1714449, Int.ofNat 682751, Int.negSucc 22439, Int.ofNat 25026, Int.ofNat 577, Int.ofNat 528, Int.ofNat 21, Int.ofNat 5,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 153538614944856142, Int.negSucc 282731262910295390, Int.ofNat 218413564566481379, Int.negSucc 137043789146852842, Int.ofNat 66503342396435771, Int.negSucc 26721985217548401, Int.ofNat 19163097923205164, Int.negSucc 26920064963228195,
    Int.ofNat 28541505944179075, Int.negSucc 15665302083162686, Int.negSucc 2448858628976650, Int.ofNat 12040727633155974, Int.negSucc 9718862046185956, Int.ofNat 2664865686484771, Int.ofNat 1926635796493648, Int.negSucc 2797098884178069,
    Int.ofNat 1785813256401263, Int.negSucc 263743998815299, Int.negSucc 894950805133807, Int.ofNat 942086261878771, Int.negSucc 124210237426222, Int.negSucc 476911205150589, Int.ofNat 339046473593137, Int.ofNat 76433132052350,
    Int.negSucc 213416542384596, Int.ofNat 71140536934289, Int.ofNat 75210578726443, Int.negSucc 80982298274890, Int.negSucc 2468245104595, Int.ofNat 49070237050897, Int.negSucc 20446391497951, Int.negSucc 20923221702305,
    Int.ofNat 21544272117295, Int.ofNat 4824292261698, Int.negSucc 17148165430330, Int.ofNat 4956064276040, Int.ofNat 11016284833310, Int.negSucc 9411339275214, Int.negSucc 3842095417074, Int.ofNat 7389131622996,
    Int.negSucc 1526800390604, Int.negSucc 2168624292783, Int.ofNat 2957289547377, Int.negSucc 1459152433160, Int.negSucc 1547163597784, Int.ofNat 1868143009893, Int.negSucc 18516845528, Int.negSucc 637994047626,
    Int.ofNat 319176688778, Int.negSucc 157070389994, Int.ofNat 7600928744, Int.ofNat 115686108130, Int.negSucc 74614630120, Int.ofNat 19439270720, Int.negSucc 7070849865, Int.negSucc 3978601511,
    Int.ofNat 6851298767, Int.negSucc 3514805853, Int.ofNat 2090525016, Int.negSucc 930840228, Int.ofNat 303250689, Int.negSucc 108402266, Int.ofNat 29655102, Int.negSucc 5799178,
    Int.ofNat 2004510, Int.negSucc 113206, Int.ofNat 85358, Int.ofNat 1380, Int.ofNat 2087, Int.ofNat 85, Int.ofNat 26, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33881569295907915, Int.ofNat 62755096522939660, Int.negSucc 50133859705354446, Int.ofNat 35700185116382656, Int.negSucc 25126368180386134, Int.ofNat 20241686215184536, Int.negSucc 17884926923230521, Int.ofNat 12925178155797834,
    Int.negSucc 3606501433748443, Int.negSucc 6088392566333696, Int.ofNat 10299353820133977, Int.negSucc 7537246123133268, Int.ofNat 1852316799278012, Int.ofNat 2006149008056359, Int.negSucc 2797098884178069, Int.ofNat 1874714637303466,
    Int.negSucc 483159192810590, Int.negSucc 724085025880891, Int.ofNat 1088513354620715, Int.negSucc 448731514560137, Int.negSucc 366878751485262, Int.ofNat 510897596440795, Int.negSucc 97521729098514, Int.negSucc 220087537151071,
    Int.ofNat 170607292756325, Int.ofNat 19903624758925, Int.negSucc 102861137932503, Int.ofNat 48589560242853, Int.ofNat 34736644744824, Int.negSucc 48308457878967, Int.ofNat 1013641419650, Int.ofNat 29029334116187,
    Int.negSucc 14154728700902, Int.negSucc 12160606130086, Int.ofNat 17301684304531, Int.ofNat 677540831209, Int.negSucc 13499832324660, Int.ofNat 6148119923315, Int.ofNat 5103121738973, Int.negSucc 7608026913474,
    Int.ofNat 1901379256186, Int.ofNat 4775701257820, Int.negSucc 3797384951320, Int.negSucc 1134654300128, Int.ofNat 2025668119183, Int.negSucc 569845047495, Int.negSucc 1370238322, Int.ofNat 357482315079,
    Int.negSucc 502729328351, Int.ofNat 121584360014, Int.ofNat 126777858889, Int.negSucc 84454907357, Int.ofNat 47199902784, Int.negSucc 28510701156, Int.negSucc 1065153093, Int.ofNat 7182232278,
    Int.negSucc 4547023531, Int.ofNat 3724385168, Int.negSucc 1706873039, Int.ofNat 646463641, Int.negSucc 259935756, Int.ofNat 70891350, Int.negSucc 17670828, Int.ofNat 5456997,
    Int.negSucc 470642, Int.ofNat 269395, Int.ofNat 1866, Int.ofNat 7626, Int.ofNat 310, Int.ofNat 110, Int.ofNat 4, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 9687351242680966, Int.negSucc 18292079613374635, Int.ofNat 15501729017303851, Int.negSucc 12006331522011282, Int.ofNat 8533971516942817, Int.negSucc 4997661446081562, Int.ofNat 871827774738411, Int.ofNat 3676561085661971,
    Int.negSucc 7108939159817544, Int.ofNat 7511123339974682, Int.negSucc 4622138964176008, Int.ofNat 522040786534204, Int.ofNat 2210381867801078, Int.negSucc 2699844717503014, Int.ofNat 1785813256401263, Int.negSucc 483159192810590,
    Int.negSucc 650561427834072, Int.ofNat 1123025895977029, Int.negSucc 665489545699845, Int.negSucc 206907506099631, Int.ofNat 595511595824477, Int.negSucc 284513332017197, Int.negSucc 159352481128590, Int.ofNat 251299885435941,
    Int.negSucc 63422066190848, Int.negSucc 92940521479007, Int.ofNat 91760156890248, Int.negSucc 4539085676375, Int.negSucc 54377897669856, Int.ofNat 31627304296496, Int.ofNat 18222504499626, Int.negSucc 28262755631605,
    Int.ofNat 2236487626854, Int.ofNat 19122661809623, Int.negSucc 11484277065052, Int.negSucc 8244585707898, Int.ofNat 13295692788354, Int.negSucc 1869601141309, Int.negSucc 9272153378965, Int.ofNat 6157692206539,
    Int.ofNat 3117097673630, Int.negSucc 4253538027237, Int.ofNat 846448276681, Int.ofNat 572145149573, Int.negSucc 1354614988932, Int.ofNat 1192463557391, Int.ofNat 283872511832, Int.negSucc 798002267848,
    Int.ofNat 245458577820, Int.ofNat 35635891813, Int.negSucc 54210851466, Int.ofNat 92280826922, Int.negSucc 58476878332, Int.ofNat 5779349245, Int.ofNat 2843853866, Int.negSucc 4928202540,
    Int.ofNat 5925089719, Int.negSucc 2767397829, Int.ofNat 1294510828, Int.negSucc 562974817, Int.ofNat 159357616, Int.negSucc 48828923, Int.ofNat 13824210, Int.negSucc 1703896,
    Int.ofNat 788666, Int.negSucc 4165, Int.ofNat 25865, Int.ofNat 1031, Int.ofNat 429, Int.ofNat 19, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 566338039899133, Int.ofNat 787521034010369, Int.ofNat 152125025552377, Int.negSucc 1461188218876191, Int.ofNat 2908312123332745, Int.negSucc 4277173759869562, Int.ofNat 5246333161418903, Int.negSucc 5316574837472922,
    Int.ofNat 4062623074876977, Int.negSucc 1667414440748743, Int.negSucc 883178265370787, Int.ofNat 2400965996106131, Int.negSucc 2443530539438278, Int.ofNat 1483603024795049, Int.negSucc 263743998815299, Int.negSucc 724085025880891,
    Int.ofNat 1123025895977029, Int.negSucc 738135019166324, Int.negSucc 93649669447427, Int.ofNat 613164183565607, Int.negSucc 428963412219315, Int.negSucc 64236938380589, Int.ofNat 292160610867405, Int.negSucc 153353335455251,
    Int.negSucc 58886311853640, Int.ofNat 119220247530827, Int.negSucc 48460254361652, Int.negSucc 38010768385357, Int.ofNat 55403153300751, Int.negSucc 8253063578563, Int.negSucc 30927723875337, Int.ofNat 20778486697982,
    Int.ofNat 9537980019712, Int.negSucc 18813098101919, Int.ofNat 4422979590403, Int.ofNat 12005527049909, Int.negSucc 10666505850620, Int.negSucc 3610948689579, Int.ofNat 8483034727541, Int.negSucc 2525257250870,
    Int.negSucc 2263112837324, Int.ofNat 3889594176084, Int.negSucc 1959029455392, Int.negSucc 1953654585008, Int.ofNat 2251238449299, Int.ofNat 12728286109, Int.negSucc 693706177536, Int.ofNat 344405231160,
    Int.negSucc 224849941797, Int.ofNat 23733117798, Int.ofNat 144904238123, Int.negSucc 85793268727, Int.ofNat 20584063498, Int.negSucc 9998782002, Int.negSucc 4237761030, Int.ofNat 8078591799,
    Int.negSucc 3929650757, Int.ofNat 2424573549, Int.negSucc 1098756346, Int.ofNat 338625482, Int.negSucc 122830184, Int.ofNat 32718653, Int.negSucc 5509530, Int.ofNat 2146383,
    Int.negSucc 45709, Int.ofNat 81628, Int.ofNat 3126, Int.ofNat 1552, Int.ofNat 72, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1759212804954098, Int.ofNat 3549539177586329, Int.negSucc 3612299632231915, Int.ofNat 3612062032077472, Int.negSucc 3433967032279011, Int.ofNat 2951610083411373, Int.negSucc 2073141945137775, Int.ofNat 801836589774436,
    Int.ofNat 645526683221336, Int.negSucc 1830945858271095, Int.ofNat 2294107778477278, Int.negSucc 1889412727933737, Int.ofNat 910784325110378, Int.ofNat 150645374080882, Int.negSucc 894950805133807, Int.ofNat 1088513354620715,
    Int.negSucc 665489545699845, Int.negSucc 93649669447427, Int.ofNat 610737479102535, Int.negSucc 506925065421846, Int.ofNat 19720642170209, Int.ofNat 299253734291099, Int.negSucc 228215151595374, Int.negSucc 8169579183962,
    Int.ofNat 129650888424290, Int.negSucc 85850802384455, Int.negSucc 11044738131872, Int.ofNat 60856393222175, Int.negSucc 36310719751446, Int.negSucc 18980451289486, Int.ofNat 34673716323002, Int.negSucc 6071885753674,
    Int.negSucc 18796541798093, Int.ofNat 16487661588464, Int.ofNat 3925035510862, Int.negSucc 15573764350681, Int.ofNat 5921245911373, Int.ofNat 6928836421630, Int.negSucc 8786449314279, Int.ofNat 1473474037239,
    Int.ofNat 5843409530086, Int.negSucc 4127454673753, Int.negSucc 1518676221856, Int.ofNat 2236669670032, Int.negSucc 594876152364, Int.ofNat 79928920587, Int.ofNat 406448774134, Int.negSucc 628415969815,
    Int.ofNat 131887204337, Int.ofNat 163917954235, Int.negSucc 91449822885, Int.ofNat 50840768714, Int.negSucc 33697911518, Int.negSucc 2182368056, Int.ofNat 8534878952, Int.negSucc 4832968456,
    Int.ofNat 4208691322, Int.negSucc 1923095987, Int.ofNat 683112257, Int.negSucc 281775754, Int.ofNat 72684014, Int.negSucc 16133003, Int.ofNat 5441491, Int.negSucc 229532,
    Int.ofNat 240215, Int.ofNat 8606, Int.ofNat 5239, Int.ofNat 256, Int.ofNat 44, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 482038628447031, Int.negSucc 902211367816566, Int.ofNat 714830715972660, Int.negSucc 391192619158768, Int.negSucc 63721645664699, Int.ofNat 621796553838887, Int.negSucc 1202987319491908, Int.ofNat 1674287349736220,
    Int.negSucc 1861137433225469, Int.ofNat 1629747749763141, Int.negSucc 988418630763542, Int.ofNat 137345799687566, Int.ofNat 616556613583650, Int.negSucc 1016645617081515, Int.ofNat 942086261878771, Int.negSucc 448731514560137,
    Int.negSucc 206907506099631, Int.ofNat 613164183565607, Int.negSucc 506925065421846, Int.ofNat 53253495945509, Int.ofNat 296597507522336, Int.negSucc 276753333036804, Int.ofNat 40632445296900, Int.ofNat 126715739342747,
    Int.negSucc 117147229254011, Int.ofNat 17919396410390, Int.ofNat 53106265673707, Int.negSucc 54854756131739, Int.ofNat 4079467543254, Int.ofNat 35806241571094, Int.negSucc 23182584553850, Int.negSucc 10268759952976,
    Int.ofNat 22227725399665, Int.negSucc 6419510478853, Int.negSucc 12550716495026, Int.ofNat 13032149541601, Int.ofNat 584794535535, Int.negSucc 10766043664221, Int.ofNat 5898915703356, Int.ofNat 4226985292683,
    Int.negSucc 4783530757271, Int.ofNat 657458967914, Int.ofNat 768452406229, Int.negSucc 1566947579174, Int.ofNat 1368935415435, Int.ofNat 413258256709, Int.negSucc 970884612911, Int.ofNat 239253991664,
    Int.ofNat 72275279721, Int.negSucc 58309055467, Int.ofNat 104196451336, Int.negSucc 65410241185, Int.ofNat 2229900770, Int.ofNat 4344429855, Int.negSucc 5121294496, Int.ofNat 6662748575,
    Int.negSucc 2994334606, Int.ofNat 1311232792, Int.negSucc 589381101, Int.ofNat 152393137, Int.negSucc 43137359, Int.ofNat 12876597, Int.negSucc 892394, Int.ofNat 660304,
    Int.ofNat 21266, Int.ofNat 16558, Int.ofNat 849, Int.ofNat 156, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 581939189796454, Int.negSucc 1186145099920305, Int.ofNat 1242378480017165, Int.negSucc 1318769591625809, Int.ofNat 1377731539459855, Int.negSucc 1377599477132020, Int.ofNat 1259745575203780, Int.negSucc 984570861788086,
    Int.ofNat 539745133285273, Int.ofNat 11460502481861, Int.negSucc 541455926666313, Int.ofNat 882817239575051, Int.negSucc 916368751440668, Int.ofNat 626419475435290, Int.negSucc 124210237426222, Int.negSucc 366878751485262,
    Int.ofNat 595511595824477, Int.negSucc 428963412219315, Int.ofNat 19720642170209, Int.ofNat 296597507522336, Int.negSucc 293785845362988, Int.ofNat 67666297039514, Int.ofNat 120235410914238, Int.negSucc 138509310334714,
    Int.ofNat 43520450269507, Int.ofNat 43541853760610, Int.negSucc 64225849604967, Int.ofNat 26356053797042, Int.ofNat 25209242975476, Int.negSucc 36841795766900, Int.ofNat 5492882024424, Int.ofNat 21760239701706,
    Int.negSucc 16511049922833, Int.negSucc 3536289805449, Int.ofNat 14795080816409, Int.negSucc 8443058362662, Int.negSucc 6638911613922, Int.ofNat 9657709453754, Int.negSucc 1289934835827, Int.negSucc 3730794751271,
    Int.ofNat 4147884525821, Int.negSucc 1554584427252, Int.negSucc 2524955374110, Int.ofNat 2501999371774, Int.ofNat 260212731312, Int.negSucc 907995091381, Int.ofNat 334577447267, Int.negSucc 206713034495,
    Int.ofNat 14101831515, Int.ofNat 176295551392, Int.negSucc 94148273458, Int.ofNat 12853230268, Int.negSucc 8210627868, Int.negSucc 4817702208, Int.ofNat 9350583687, Int.negSucc 4098200494,
    Int.ofNat 2392998467, Int.negSucc 1121444819, Int.ofNat 303492370, Int.negSucc 105866752, Int.ofNat 28503777, Int.negSucc 2974735, Int.ofNat 1697788, Int.ofNat 46016,
    Int.ofNat 49103, Int.ofNat 2638, Int.ofNat 517, Int.ofNat 17, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 342672982110555, Int.ofNat 667790640668583, Int.negSucc 611414201082378, Int.ofNat 511161110459160, Int.negSucc 357871073195756, Int.ofNat 149852696814586, Int.ofNat 107108064987872, Int.negSucc 382856770030940,
    Int.ofNat 628940977449401, Int.negSucc 772921272351495, Int.ofNat 754294843422836, Int.negSucc 544313881720352, Int.ofNat 189227006684049, Int.ofNat 202059789094555, Int.negSucc 476911205150589, Int.ofNat 510897596440795,
    Int.negSucc 284513332017197, Int.negSucc 64236938380589, Int.ofNat 299253734291099, Int.negSucc 276753333036804, Int.ofNat 67666297039514, Int.ofNat 117552625322459, Int.negSucc 146799925043308, Int.ofNat 60007077912546,
    Int.ofNat 34562074158759, Int.negSucc 68277643489189, Int.ofNat 39886419547885, Int.ofNat 11393460594515, Int.negSucc 41061853573847, Int.ofNat 22208751260023, Int.ofNat 15885439091886, Int.negSucc 24464845080239,
    Int.ofNat 6417394457693, Int.ofNat 12553902090385, Int.negSucc 15437050940445, Int.ofNat 784153867125, Int.ofNat 10640776655766, Int.negSucc 7874704865251, Int.negSucc 1147665457183, Int.ofNat 7015610606349,
    Int.negSucc 3695425595262, Int.negSucc 2597584885710, Int.ofNat 2700158977195, Int.negSucc 271520553396, Int.negSucc 181062067817, Int.ofNat 446309241578, Int.negSucc 665979370787, Int.ofNat 102881389216,
    Int.ofNat 231862190508, Int.negSucc 102492771783, Int.ofNat 38819522886, Int.negSucc 31709203699, Int.negSucc 4566611720, Int.ofNat 10971302140, Int.negSucc 4854812380, Int.ofNat 4132717586,
    Int.negSucc 1931207579, Int.ofNat 578072758, Int.negSucc 239181768, Int.ofNat 59176665, Int.negSucc 8840020, Int.ofNat 4087749, Int.ofNat 82042, Int.ofNat 136912,
    Int.ofNat 7711, Int.ofNat 1609, Int.ofNat 55, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 177081284487160, Int.ofNat 366421925993079, Int.negSucc 402231587181778, Int.ofNat 456032303580542, Int.negSucc 519137632174157, Int.ofNat 575312903239221, Int.negSucc 604737558755566, Int.ofNat 580927875596501,
    Int.negSucc 484174185306184, Int.ofNat 303952856419875, Int.negSucc 61380406340911, Int.negSucc 195948630562632, Int.ofNat 389785172485419, Int.negSucc 449649943682203, Int.ofNat 339046473593137, Int.negSucc 97521729098514,
    Int.negSucc 159352481128590, Int.ofNat 292160610867405, Int.negSucc 228215151595374, Int.ofNat 40632445296900, Int.ofNat 120235410914238, Int.negSucc 146799925043308, Int.ofNat 65305570204776, Int.ofNat 27082080241086,
    Int.negSucc 68728680957011, Int.ofNat 48014303887475, Int.ofNat 123888308794, Int.negSucc 36603714186527, Int.ofNat 33320710974608, Int.ofNat 4395898922079, Int.negSucc 27178635413759, Int.ofNat 15346403014026,
    Int.ofNat 7782502907889, Int.negSucc 17443664149719, Int.ofNat 7525530443220, Int.ofNat 7203638195065, Int.negSucc 11689912541142, Int.ofNat 2966972038295, Int.ofNat 6938923714267, Int.negSucc 5102665594852,
    Int.negSucc 899043107509, Int.ofNat 1721202792786, Int.negSucc 1361923207953, Int.ofNat 1094891419559, Int.ofNat 602813315277, Int.negSucc 1134289832767, Int.ofNat 177795166841, Int.ofNat 194450216296,
    Int.negSucc 75749363922, Int.ofNat 93562979554, Int.negSucc 64419174863, Int.negSucc 5011648687, Int.ofNat 9025730259, Int.negSucc 4931894922, Int.ofNat 6691134138, Int.negSucc 2981915025,
    Int.ofNat 1060006657, Int.negSucc 498066888, Int.ofNat 115616198, Int.negSucc 23880706, Int.ofNat 9222656, Int.ofNat 96794, Int.ofNat 359602, Int.ofNat 21239,
    Int.ofNat 4707, Int.ofNat 165, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 196838247777365, Int.negSucc 389727759895507, Int.ofNat 374299952379721, Int.negSucc 346149886151617, Int.ofNat 298172224926977, Int.negSucc 226786980143610, Int.ofNat 127696296964565, Int.negSucc 3943310618596,
    Int.negSucc 132740325286319, Int.ofNat 260574631785836, Int.negSucc 345488427938680, Int.ofNat 358017275932310, Int.negSucc 275892067368497, Int.ofNat 116194298661461, Int.ofNat 76433132052350, Int.negSucc 220087537151071,
    Int.ofNat 251299885435941, Int.negSucc 153353335455251, Int.negSucc 8169579183962, Int.ofNat 126715739342747, Int.negSucc 138509310334714, Int.ofNat 60007077912546, Int.ofNat 27082080241086, Int.negSucc 68199597111772,
    Int.ofNat 53749945834616, Int.negSucc 7687382535280, Int.negSucc 31713441899348, Int.ofNat 38442723507400, Int.negSucc 8847871845655, Int.negSucc 23687304620807, Int.ofNat 23915808759314, Int.ofNat 346285341575,
    Int.negSucc 16125776717382, Int.ofNat 12382587113939, Int.ofNat 511203517944, Int.negSucc 11294124580187, Int.ofNat 8051702893296, Int.ofNat 3201900475803, Int.negSucc 5819560929006, Int.ofNat 2594193424833,
    Int.ofNat 57702017939, Int.negSucc 2845959573753, Int.ofNat 2372091115028, Int.ofNat 733693481745, Int.negSucc 1295652693981, Int.ofNat 238522591231, Int.negSucc 30494999496, Int.negSucc 15799029439,
    Int.ofNat 185622207001, Int.negSucc 97405748124, Int.negSucc 4553313539, Int.negSucc 27087764, Int.negSucc 4532869743, Int.ofNat 10002224505, Int.negSucc 4060376125, Int.ofNat 1880266593,
    Int.negSucc 955410097, Int.ofNat 213571177, Int.negSucc 59318044, Int.ofNat 19504496, Int.negSucc 48270, Int.ofNat 891237, Int.ofNat 55232, Int.ofNat 12981,
    Int.ofNat 467, Int.ofNat 17, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 37009271890190, Int.negSucc 79238567032114, Int.ofNat 98913960872956, Int.negSucc 127613606890498, Int.ofNat 167199077371882, Int.negSucc 208876365387872, Int.ofNat 249496507756986, Int.negSucc 274792454656407,
    Int.ofNat 276314899106562, Int.negSucc 239736739247268, Int.ofNat 162737675195978, Int.negSucc 50428967552248, Int.negSucc 73708867283706, Int.ofNat 173694639908527, Int.negSucc 213416542384596, Int.ofNat 170607292756325,
    Int.negSucc 63422066190848, Int.negSucc 58886311853640, Int.ofNat 129650888424290, Int.negSucc 117147229254011, Int.ofNat 43520450269507, Int.ofNat 34562074158759, Int.negSucc 68728680957011, Int.ofNat 53749945834616,
    Int.negSucc 10737808654540, Int.negSucc 30612012827772, Int.ofNat 40931289808088, Int.negSucc 17125635992641, Int.negSucc 17714669273562, Int.ofNat 30380886988090, Int.negSucc 8752883109265, Int.negSucc 14361870081587,
    Int.ofNat 16433594806775, Int.negSucc 5848193076613, Int.negSucc 8491068643983, Int.ofNat 12158823498868, Int.negSucc 2428563199814, Int.negSucc 5655705472865, Int.ofNat 6571101025523, Int.negSucc 1636587446653,
    Int.negSucc 4027131081697, Int.ofNat 3019518627739, Int.ofNat 598362989105, Int.negSucc 866925036422, Int.ofNat 343973986145, Int.negSucc 487653677808, Int.ofNat 50634356506, Int.ofNat 300209700326,
    Int.negSucc 114852583291, Int.ofNat 4296918892, Int.negSucc 19624991098, Int.negSucc 5002428936, Int.ofNat 13461772224, Int.negSucc 4726850522, Int.ofNat 3231781694, Int.negSucc 1683474686,
    Int.ofNat 375471039, Int.negSucc 136485884, Int.ofNat 38658721, Int.negSucc 775540, Int.ofNat 2087574, Int.ofNat 135819, Int.ofNat 33797, Int.ofNat 1245,
    Int.ofNat 48, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104448438294512, Int.ofNat 207762250326309, Int.negSucc 206200525920895, Int.ofNat 200131045839794, Int.negSucc 189404326057264, Int.ofNat 168240685704889, Int.negSucc 135968060109573, Int.ofNat 88005459722805,
    Int.negSucc 27573179058903, Int.negSucc 42297965309054, Int.ofNat 108850224129366, Int.negSucc 157866089477911, Int.ofNat 172355147553055, Int.negSucc 141727563063257, Int.ofNat 71140536934289, Int.ofNat 19903624758925,
    Int.negSucc 92940521479007, Int.ofNat 119220247530827, Int.negSucc 85850802384455, Int.ofNat 17919396410390, Int.ofNat 43541853760610, Int.negSucc 68277643489189, Int.ofNat 48014303887475, Int.negSucc 7687382535280,
    Int.negSucc 30612012827772, Int.ofNat 41914951988843, Int.negSucc 19264478666920, Int.negSucc 13687017898511, Int.ofNat 31872004994971, Int.negSucc 16270654002078, Int.negSucc 11878396896427, Int.ofNat 19845494050769,
    Int.negSucc 9740518963651, Int.negSucc 5744440850249, Int.ofNat 13222038747695, Int.negSucc 7136977989900, Int.negSucc 3824649754525, Int.ofNat 9039520513860, Int.negSucc 3281170596661, Int.negSucc 3927795564225,
    Int.ofNat 2851365662574, Int.negSucc 138353288405, Int.ofNat 151266164078, Int.ofNat 591708921953, Int.negSucc 1088777407464, Int.ofNat 82074788757, Int.ofNat 380564154313, Int.negSucc 100302998697,
    Int.ofNat 37665816284, Int.negSucc 50763662151, Int.negSucc 9017000497, Int.ofNat 15543153799, Int.negSucc 4405679706, Int.ofNat 5369775963, Int.negSucc 2707764642, Int.ofNat 633876490,
    Int.negSucc 292414896, Int.ofNat 71755464, Int.negSucc 3162039, Int.ofNat 4628097, Int.ofNat 316273, Int.ofNat 83194, Int.ofNat 3139, Int.ofNat 124,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7801069197572, Int.negSucc 11829800328874, Int.ofNat 3523904791510, Int.ofNat 12354725306426, Int.negSucc 32115673471270, Int.ofNat 58304964350585, Int.negSucc 84816933835028, Int.ofNat 112332120524556,
    Int.negSucc 130883304118001, Int.ofNat 139217158497926, Int.negSucc 126182635226164, Int.ofNat 93900403865224, Int.negSucc 40086937253177, Int.negSucc 20948842050637, Int.ofNat 75210578726443, Int.negSucc 102861137932503,
    Int.ofNat 91760156890248, Int.negSucc 48460254361652, Int.negSucc 11044738131872, Int.ofNat 53106265673707, Int.negSucc 64225849604967, Int.ofNat 39886419547885, Int.ofNat 123888308794, Int.negSucc 31713441899348,
    Int.ofNat 40931289808088, Int.negSucc 19264478666920, Int.negSucc 12532142775906, Int.ofNat 30222959990591, Int.negSucc 20021487223176, Int.negSucc 7334976711391, Int.ofNat 21343906934774, Int.negSucc 12637774974509,
    Int.negSucc 3558541834644, Int.ofNat 11547683977437, Int.negSucc 9514993011374, Int.negSucc 17382574147, Int.ofNat 8805116316685, Int.negSucc 5288489825660, Int.negSucc 1960027973217, Int.ofNat 2294525540036,
    Int.negSucc 1658729659310, Int.ofNat 1373116494509, Int.ofNat 1032923828605, Int.negSucc 1587880601273, Int.ofNat 54409137738, Int.ofNat 328647189845, Int.negSucc 48484006240, Int.ofNat 117816967332,
    Int.negSucc 89050845507, Int.negSucc 19520844772, Int.ofNat 13528416877, Int.negSucc 2741977568, Int.ofNat 8570725188, Int.negSucc 3925947190, Int.ofNat 1039235641, Int.negSucc 585588438,
    Int.ofNat 124524153, Int.negSucc 9620596, Int.ofNat 9724512, Int.ofNat 698321, Int.ofNat 193864, Int.ofNat 7485, Int.ofNat 301, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 53260334709216, Int.negSucc 106271823368200, Int.ofNat 108198307338017, Int.negSucc 108745299104311, Int.ofNat 109272227729767, Int.negSucc 105805868186650, Int.ofNat 98149616644303, Int.negSucc 83098201328237,
    Int.ofNat 59803194354549, Int.negSucc 28718255177079, Int.negSucc 8973337915658, Int.ofNat 45632833003694, Int.negSucc 76484885264645, Int.ofNat 88867468895984, Int.negSucc 80982298274890, Int.ofNat 48589560242853,
    Int.negSucc 4539085676375, Int.negSucc 38010768385357, Int.ofNat 60856393222175, Int.negSucc 54854756131739, Int.ofNat 26356053797042, Int.ofNat 11393460594515, Int.negSucc 36603714186527, Int.ofNat 38442723507400,
    Int.negSucc 17125635992641, Int.negSucc 13687017898511, Int.ofNat 30222959990591, Int.negSucc 20898979218104, Int.negSucc 3003221942584, Int.ofNat 20815561449876, Int.negSucc 16474155391130, Int.negSucc 1040430723582,
    Int.ofNat 9910166434805, Int.negSucc 10437402383429, Int.ofNat 4378164325895, Int.ofNat 6472246082372, Int.negSucc 7631560547285, Int.ofNat 1474824526360, Int.ofNat 1907208337762, Int.negSucc 3726930021620,
    Int.ofNat 2252449782982, Int.ofNat 1568548923443, Int.negSucc 1681732038072, Int.ofNat 48876313, Int.ofNat 43716287288, Int.ofNat 22625416680, Int.ofNat 261399245936, Int.negSucc 122744228930,
    Int.negSucc 36725498605, Int.ofNat 3666150542, Int.negSucc 291989551, Int.ofNat 13015703134, Int.negSucc 4997664517, Int.ofNat 1675082978, Int.negSucc 1099443761, Int.ofNat 201467422,
    Int.negSucc 25001256, Int.ofNat 19390715, Int.ofNat 1463681, Int.ofNat 428151, Int.ofNat 16911, Int.ofNat 691, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17748303747574, Int.ofNat 33466423499930, Int.negSucc 29868017645991, Int.ofNat 22020008832169, Int.negSucc 12274514777059, Int.negSucc 1757135510920, Int.ofNat 17367567027829, Int.negSucc 35575508307349,
    Int.ofNat 52649014142156, Int.negSucc 67112438312697, Int.ofNat 74565302861924, Int.negSucc 71809757809561, Int.ofNat 57190993504476, Int.negSucc 30289622918069, Int.negSucc 2468245104595, Int.ofNat 34736644744824,
    Int.negSucc 54377897669856, Int.ofNat 55403153300751, Int.negSucc 36310719751446, Int.ofNat 4079467543254, Int.ofNat 25209242975476, Int.negSucc 41061853573847, Int.ofNat 33320710974608, Int.negSucc 8847871845655,
    Int.negSucc 17714669273562, Int.ofNat 31872004994971, Int.negSucc 20021487223176, Int.negSucc 3003221942584, Int.ofNat 20203248420948, Int.negSucc 19876880266934, Int.ofNat 1673513978661, Int.ofNat 10342118228724,
    Int.negSucc 11487236672641, Int.ofNat 7021500433783, Int.ofNat 3913257240880, Int.negSucc 9282027476315, Int.ofNat 5057050149676, Int.ofNat 1672233414779, Int.negSucc 5656011467835, Int.ofNat 2533538848265,
    Int.ofNat 1915718628608, Int.negSucc 1217686168136, Int.ofNat 24602369735, Int.negSucc 504459559767, Int.ofNat 68262923872, Int.ofNat 459256965034, Int.negSucc 133809667794, Int.negSucc 53446183787,
    Int.negSucc 17945007054, Int.ofNat 554762257, Int.ofNat 18577175277, Int.negSucc 5233217256, Int.ofNat 2682326260, Int.negSucc 1940061145, Int.ofNat 302427864, Int.negSucc 58134844,
    Int.ofNat 36737169, Int.ofNat 2915427, Int.ofNat 897111, Int.ofNat 36239, Int.ofNat 1507, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24890867824114, Int.ofNat 51328692408206, Int.negSucc 52051498010632, Int.ofNat 55460727672385, Int.negSucc 57167782671864, Int.ofNat 60189789920727, Int.negSucc 59669456405699, Int.ofNat 58027587129072,
    Int.negSucc 50576060664168, Int.ofNat 39465754173309, Int.negSucc 22125832506877, Int.ofNat 1407318275644, Int.ofNat 20395429482169, Int.negSucc 39629352723554, Int.ofNat 49070237050897, Int.negSucc 48308457878967,
    Int.ofNat 31627304296496, Int.negSucc 8253063578563, Int.negSucc 18980451289486, Int.ofNat 35806241571094, Int.negSucc 36841795766900, Int.ofNat 22208751260023, Int.ofNat 4395898922079, Int.negSucc 23687304620807,
    Int.ofNat 30380886988090, Int.negSucc 16270654002078, Int.negSucc 7334976711391, Int.ofNat 20815561449876, Int.negSucc 19876880266934, Int.ofNat 2924783367667, Int.ofNat 11730243204818, Int.negSucc 12927560344113,
    Int.ofNat 7004625864232, Int.ofNat 2629683361376, Int.negSucc 9048270423597, Int.ofNat 7387280409409, Int.ofNat 888420145788, Int.negSucc 6632357238243, Int.ofNat 2541854446646, Int.ofNat 1709183893774,
    Int.negSucc 373407728499, Int.ofNat 277054892994, Int.negSucc 1206247632493, Int.ofNat 28479004588, Int.ofNat 656990439435, Int.negSucc 103108640357, Int.negSucc 50680931607, Int.negSucc 53718473595,
    Int.negSucc 5224946746, Int.ofNat 24535969017, Int.negSucc 3533258079, Int.ofNat 4289119360, Int.negSucc 3224426611, Int.ofNat 417778165, Int.negSucc 123630124, Int.ofNat 66206705,
    Int.ofNat 5523879, Int.ofNat 1785073, Int.ofNat 73729, Int.ofNat 3119, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16235838881585, Int.negSucc 32356685009762, Int.ofNat 30046493684600, Int.negSucc 27437409559742, Int.ofNat 22011186523421, Int.negSucc 16266843167162, Int.ofNat 6916920201499, Int.ofNat 2097131193278,
    Int.negSucc 14637630322485, Int.ofNat 24560519083016, Int.negSucc 35804161241303, Int.ofNat 40291751070652, Int.negSucc 41980961410253, Int.ofNat 33677255504478, Int.negSucc 20446391497951, Int.ofNat 1013641419650,
    Int.ofNat 18222504499626, Int.negSucc 30927723875337, Int.ofNat 34673716323002, Int.negSucc 23182584553850, Int.ofNat 5492882024424, Int.ofNat 15885439091886, Int.negSucc 27178635413759, Int.ofNat 23915808759314,
    Int.negSucc 8752883109265, Int.negSucc 11878396896427, Int.ofNat 21343906934774, Int.negSucc 16474155391130, Int.ofNat 1673513978661, Int.ofNat 11730243204818, Int.negSucc 13650418276061, Int.ofNat 5921379426241,
    Int.ofNat 2611515435459, Int.negSucc 7085590243400, Int.ofNat 7971207664203, Int.negSucc 1048769575966, Int.negSucc 6236546844265, Int.ofNat 2968168407344, Int.ofNat 709901501336, Int.ofNat 365779794952,
    Int.ofNat 877425103042, Int.negSucc 1806768051449, Int.negSucc 147033362734, Int.ofNat 752142860835, Int.negSucc 18465296659, Int.ofNat 3202081473, Int.negSucc 102672388749, Int.negSucc 25398873979,
    Int.ofNat 29333718691, Int.ofNat 1555965754, Int.ofNat 6834002476, Int.negSucc 5057607205, Int.ofNat 523309055, Int.negSucc 243398916, Int.ofNat 113620969, Int.ofNat 9964539,
    Int.ofNat 3375967, Int.ofNat 142543, Int.ofNat 6134, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9946717020099, Int.negSucc 21426829948905, Int.ofNat 21737633739671, Int.negSucc 24892343939411, Int.ofNat 26611465272488, Int.negSucc 30375808010802, Int.ofNat 32150415396503, Int.negSucc 34349057973721,
    Int.ofNat 33661643922350, Int.negSucc 31089348889416, Int.ofNat 25067863456029, Int.negSucc 15438500366946, Int.ofNat 3859190566733, Int.ofNat 10065808612527, Int.negSucc 20923221702305, Int.ofNat 29029334116187,
    Int.negSucc 28262755631605, Int.ofNat 20778486697982, Int.negSucc 6071885753674, Int.negSucc 10268759952976, Int.ofNat 21760239701706, Int.negSucc 24464845080239, Int.ofNat 15346403014026, Int.ofNat 346285341575,
    Int.negSucc 14361870081587, Int.ofNat 19845494050769, Int.negSucc 12637774974509, Int.negSucc 1040430723582, Int.ofNat 10342118228724, Int.negSucc 12927560344113, Int.ofNat 5921379426241, Int.ofNat 2809794860583,
    Int.negSucc 5189408201056, Int.ofNat 7502130842052, Int.negSucc 3721663952332, Int.negSucc 4790794883563, Int.ofNat 4235868465214, Int.negSucc 1000101822890, Int.ofNat 487337121074, Int.ofNat 1838048202779,
    Int.negSucc 2002818613300, Int.negSucc 472548862452, Int.ofNat 621545876281, Int.ofNat 118177655338, Int.ofNat 146348998961, Int.negSucc 159246701750, Int.negSucc 69333728642, Int.ofNat 30540743919,
    Int.ofNat 11621828087, Int.ofNat 10760632559, Int.negSucc 7501401855, Int.ofNat 576946760, Int.negSucc 446998752, Int.ofNat 185879248, Int.ofNat 17127351, Int.ofNat 6073068,
    Int.ofNat 262096, Int.ofNat 11476, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 12271406664669, Int.ofNat 24813505673882, Int.negSucc 23668973168246, Int.ofNat 22925516279373, Int.negSucc 20485660029863, Int.ofNat 18074647601731, Int.negSucc 13611537940245, Int.ofNat 8789714664884,
    Int.negSucc 2006257620806, Int.negSucc 5040280300976, Int.ofNat 12713469178354, Int.negSucc 19478145253727, Int.ofNat 23905170120054, Int.negSucc 25419266060154, Int.ofNat 21544272117295, Int.negSucc 14154728700902,
    Int.ofNat 2236487626854, Int.ofNat 9537980019712, Int.negSucc 18796541798093, Int.ofNat 22227725399665, Int.negSucc 16511049922833, Int.ofNat 6417394457693, Int.ofNat 7782502907889, Int.negSucc 16125776717382,
    Int.ofNat 16433594806775, Int.negSucc 9740518963651, Int.negSucc 3558541834644, Int.ofNat 9910166434805, Int.negSucc 11487236672641, Int.ofNat 7004625864232, Int.ofNat 2611515435459, Int.negSucc 5189408201056,
    Int.ofNat 7157215917507, Int.negSucc 5706800191568, Int.negSucc 3237048144447, Int.ofNat 5999330565288, Int.negSucc 2972338930908, Int.negSucc 172492989097, Int.ofNat 3025234417014, Int.negSucc 1613574763140,
    Int.negSucc 913287622512, Int.ofNat 177507538234, Int.ofNat 288979067063, Int.ofNat 409559065558, Int.negSucc 213923366426, Int.negSucc 145379353097, Int.ofNat 25227846376, Int.ofNat 27997344289,
    Int.ofNat 16559063437, Int.negSucc 10542404209, Int.ofNat 520117280, Int.negSucc 769636692, Int.ofNat 290172654, Int.ofNat 28071068, Int.ofNat 10398903, Int.ofNat 458668,
    Int.ofNat 20443, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3576396480695, Int.ofNat 6536055206027, Int.negSucc 8470196572482, Int.ofNat 9062996203345, Int.negSucc 12195484148645, Int.ofNat 13618573362748, Int.negSucc 17369226933347, Int.ofNat 18703652058001,
    Int.negSucc 21658335941094, Int.ofNat 21247457507601, Int.negSucc 21133304392771, Int.ofNat 17119175099814, Int.negSucc 11983798250405, Int.ofNat 4254367374966, Int.ofNat 4824292261698, Int.negSucc 12160606130086,
    Int.ofNat 19122661809623, Int.negSucc 18813098101919, Int.ofNat 16487661588464, Int.negSucc 6419510478853, Int.negSucc 3536289805449, Int.ofNat 12553902090385, Int.negSucc 17443664149719, Int.ofNat 12382587113939,
    Int.negSucc 5848193076613, Int.negSucc 5744440850249, Int.ofNat 11547683977437, Int.negSucc 10437402383429, Int.ofNat 7021500433783, Int.ofNat 2629683361376, Int.negSucc 7085590243400, Int.ofNat 7502130842052,
    Int.negSucc 5706800191568, Int.negSucc 2577155521054, Int.ofNat 7295870877651, Int.negSucc 4548775031185, Int.negSucc 1250196916462, Int.ofNat 4186988640177, Int.negSucc 726205425488, Int.negSucc 1393559624524,
    Int.negSucc 569952772200, Int.ofNat 465805626972, Int.ofNat 798347039956, Int.negSucc 256075318421, Int.negSucc 257242578242, Int.ofNat 10816382909, Int.ofNat 51276147800, Int.ofNat 24638593833,
    Int.negSucc 14071337578, Int.ofNat 286218742, Int.negSucc 1246830644, Int.ofNat 432667778, Int.ofNat 43898331, Int.ofNat 16959247, Int.ofNat 764447, Int.ofNat 34691,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9103306308243, Int.negSucc 18660813492128, Int.ofNat 18025553287496, Int.negSucc 18052647058424, Int.ofNat 17097851535207, Int.negSucc 16072054777299, Int.ofNat 14356394883650, Int.negSucc 11430370657349,
    Int.ofNat 8486939858790, Int.negSucc 3115164623792, Int.negSucc 909862767339, Int.ofNat 7970373173370, Int.negSucc 11473051123277, Int.ofNat 17247425239802, Int.negSucc 17148165430330, Int.ofNat 17301684304531,
    Int.negSucc 11484277065052, Int.ofNat 4422979590403, Int.ofNat 3925035510862, Int.negSucc 12550716495026, Int.ofNat 14795080816409, Int.negSucc 15437050940445, Int.ofNat 7525530443220, Int.ofNat 511203517944,
    Int.negSucc 8491068643983, Int.ofNat 13222038747695, Int.negSucc 9514993011374, Int.ofNat 4378164325895, Int.ofNat 3913257240880, Int.negSucc 9048270423597, Int.ofNat 7971207664203, Int.negSucc 3721663952332,
    Int.negSucc 3237048144447, Int.ofNat 7295870877651, Int.negSucc 5150678845456, Int.negSucc 2058390497732, Int.ofNat 5035444434507, Int.ofNat 294850773123, Int.negSucc 1821031181279, Int.negSucc 1481360979589,
    Int.ofNat 620688709972, Int.ofNat 1278822021190, Int.negSucc 278213104318, Int.negSucc 400544594920, Int.negSucc 13754590428, Int.ofNat 80867712667, Int.ofNat 35143780300, Int.negSucc 17884932678,
    Int.negSucc 183194437, Int.negSucc 1905491376, Int.ofNat 616773644, Int.ofNat 65540880, Int.ofNat 26357624, Int.ofNat 1214122, Int.ofNat 56118, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 465429129174, Int.ofNat 380038020362, Int.ofNat 1868632800493, Int.negSucc 1450956989263, Int.ofNat 4639550240912, Int.negSucc 5023331867836, Int.ofNat 8933649746371, Int.negSucc 9805129491320,
    Int.ofNat 13681289701523, Int.negSucc 14251574635556, Int.ofNat 16557524117581, Int.negSucc 15530679818539, Int.ofNat 14301182604485, Int.negSucc 10588239274246, Int.ofNat 4956064276040, Int.ofNat 677540831209,
    Int.negSucc 8244585707898, Int.ofNat 12005527049909, Int.negSucc 15573764350681, Int.ofNat 13032149541601, Int.negSucc 8443058362662, Int.ofNat 784153867125, Int.ofNat 7203638195065, Int.negSucc 11294124580187,
    Int.ofNat 12158823498868, Int.negSucc 7136977989900, Int.negSucc 17382574147, Int.ofNat 6472246082372, Int.negSucc 9282027476315, Int.ofNat 7387280409409, Int.negSucc 1048769575966, Int.negSucc 4790794883563,
    Int.ofNat 5999330565288, Int.negSucc 4548775031185, Int.negSucc 2058390497732, Int.ofNat 5346316155065, Int.ofNat 972308728234, Int.negSucc 2113556520275, Int.negSucc 2315447520020, Int.ofNat 735119255029,
    Int.ofNat 1776202778461, Int.negSucc 279625145853, Int.negSucc 561140220704, Int.negSucc 46968586509, Int.ofNat 114757841257, Int.ofNat 47761818571, Int.negSucc 21714937890, Int.negSucc 917090018,
    Int.negSucc 2752566655, Int.ofNat 841298636, Int.ofNat 93471290, Int.ofNat 39057098, Int.ofNat 1838527, Int.ofNat 86583, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6941406031947, Int.ofNat 14161295482932, Int.negSucc 14016859380958, Int.ofNat 14274723079795, Int.negSucc 14160428652310, Int.ofNat 13986641760910, Int.negSucc 13537424586668, Int.ofNat 12307829118415,
    Int.negSucc 10966257647241, Int.ofNat 8070191438655, Int.negSucc 5386730907782, Int.ofNat 791104722608, Int.ofNat 2942400464243, Int.negSucc 7912508721394, Int.ofNat 11016284833310, Int.negSucc 13499832324660,
    Int.ofNat 13295692788354, Int.negSucc 10666505850620, Int.ofNat 5921245911373, Int.ofNat 584794535535, Int.negSucc 6638911613922, Int.ofNat 10640776655766, Int.negSucc 11689912541142, Int.ofNat 8051702893296,
    Int.negSucc 2428563199814, Int.negSucc 3824649754525, Int.ofNat 8805116316685, Int.negSucc 7631560547285, Int.ofNat 5057050149676, Int.ofNat 888420145788, Int.negSucc 6236546844265, Int.ofNat 4235868465214,
    Int.negSucc 2972338930908, Int.negSucc 1250196916462, Int.ofNat 5035444434507, Int.ofNat 972308728234, Int.negSucc 2217209555407, Int.negSucc 2815188921172, Int.ofNat 802749138079, Int.ofNat 2190632878023,
    Int.negSucc 267212640799, Int.negSucc 716470782975, Int.negSucc 84332638197, Int.ofNat 149604990397, Int.ofNat 61599140885, Int.negSucc 25277782224, Int.negSucc 1894519714, Int.negSucc 3764017929,
    Int.ofNat 1098963957, Int.ofNat 127392870, Int.ofNat 55204568, Int.ofNat 2655651, Int.ofNat 127470, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2256351231747, Int.negSucc 4445665393919, Int.ofNat 3910329544031, Int.negSucc 3173788245491, Int.ofNat 2046818370946, Int.negSucc 537702595212, Int.negSucc 1139226108602, Int.ofNat 3418014768590,
    Int.negSucc 5388079857396, Int.ofNat 8066532322278, Int.negSucc 9647188060184, Int.ofNat 11728295580816, Int.negSucc 11809657727523, Int.ofNat 11770209747785, Int.negSucc 9411339275214, Int.ofNat 6148119923315,
    Int.negSucc 1869601141309, Int.negSucc 3610948689579, Int.ofNat 6928836421630, Int.negSucc 10766043664221, Int.ofNat 9657709453754, Int.negSucc 7874704865251, Int.ofNat 2966972038295, Int.ofNat 3201900475803,
    Int.negSucc 5655705472865, Int.ofNat 9039520513860, Int.negSucc 5288489825660, Int.ofNat 1474824526360, Int.ofNat 1672233414779, Int.negSucc 6632357238243, Int.ofNat 2968168407344, Int.negSucc 1000101822890,
    Int.negSucc 172492989097, Int.ofNat 4186988640177, Int.ofNat 294850773123, Int.negSucc 2113556520275, Int.negSucc 2815188921172, Int.ofNat 824781667981, Int.ofNat 2426909973954, Int.negSucc 252537771629,
    Int.negSucc 840190516437, Int.negSucc 119047582593, Int.ofNat 181210442186, Int.ofNat 75206856444, Int.negSucc 28328063615, Int.negSucc 3033109908, Int.negSucc 4878078877, Int.ofNat 1375791090,
    Int.ofNat 165991444, Int.ofNat 74455003, Int.ofNat 3660492, Int.ofNat 179147, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4612111711017, Int.negSucc 8126502537194, Int.ofNat 9512867864971, Int.negSucc 8708581388246, Int.ofNat 10223363612770, Int.negSucc 9590087387758, Int.ofNat 10856165823448, Int.negSucc 10150397839496,
    Int.ofNat 10533136038564, Int.negSucc 9439475617248, Int.ofNat 8161793148809, Int.negSucc 6482656885715, Int.ofNat 3071635812396, Int.negSucc 1086525434051, Int.negSucc 3842095417074, Int.ofNat 5103121738973,
    Int.negSucc 9272153378965, Int.ofNat 8483034727541, Int.negSucc 8786449314279, Int.ofNat 5898915703356, Int.negSucc 1289934835827, Int.negSucc 1147665457183, Int.ofNat 6938923714267, Int.negSucc 5819560929006,
    Int.ofNat 6571101025523, Int.negSucc 3281170596661, Int.negSucc 1960027973217, Int.ofNat 1907208337762, Int.negSucc 5656011467835, Int.ofNat 2541854446646, Int.ofNat 709901501336, Int.ofNat 487337121074,
    Int.ofNat 3025234417014, Int.negSucc 726205425488, Int.negSucc 1821031181279, Int.negSucc 2315447520020, Int.ofNat 802749138079, Int.ofNat 2426909973954, Int.negSucc 246219789962, Int.negSucc 908923997476,
    Int.negSucc 143734215941, Int.ofNat 205281301635, Int.ofNat 86796272382, Int.negSucc 30695584362, Int.negSucc 4193558092, Int.negSucc 5996683662, Int.ofNat 1651770220, Int.ofNat 206845940,
    Int.ofNat 95850723, Int.ofNat 4816437, Int.ofNat 240434, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3695704857484, Int.ofNat 6522823437707, Int.negSucc 7149168625968, Int.ofNat 5825824559956, Int.negSucc 6327488624409, Int.ofNat 4271594205945, Int.negSucc 4687858969610, Int.ofNat 1664424507788,
    Int.negSucc 2011199301720, Int.negSucc 1945804323354, Int.ofNat 1588723119642, Int.negSucc 5855884308609, Int.ofNat 5278091869409, Int.negSucc 8439158461437, Int.ofNat 7389131622996, Int.negSucc 7608026913474,
    Int.ofNat 6157692206539, Int.negSucc 2525257250870, Int.ofNat 1473474037239, Int.ofNat 4226985292683, Int.negSucc 3730794751271, Int.ofNat 7015610606349, Int.negSucc 5102665594852, Int.ofNat 2594193424833,
    Int.negSucc 1636587446653, Int.negSucc 3927795564225, Int.ofNat 2294525540036, Int.negSucc 3726930021620, Int.ofNat 2533538848265, Int.ofNat 1709183893774, Int.ofNat 365779794952, Int.ofNat 1838048202779,
    Int.negSucc 1613574763140, Int.negSucc 1393559624524, Int.negSucc 1481360979589, Int.ofNat 735119255029, Int.ofNat 2190632878023, Int.negSucc 252537771629, Int.negSucc 908923997476, Int.negSucc 152680032839,
    Int.ofNat 218304517719, Int.ofNat 94614821219, Int.negSucc 32292454669, Int.negSucc 5202761185, Int.negSucc 6997194828, Int.ofNat 1902945111, Int.ofNat 246576011, Int.ofNat 117813625,
    Int.ofNat 6051421, Int.ofNat 308249, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 1886257395430, Int.ofNat 1320899933808, Int.negSucc 4078610251170, Int.ofNat 1973258632011, Int.negSucc 4930382338833, Int.ofNat 3199023919679, Int.negSucc 6090437214576, Int.ofNat 4762420310176,
    Int.negSucc 7066729513254, Int.ofNat 6160188208655, Int.negSucc 7087518793687, Int.ofNat 6597832318005, Int.negSucc 5324005184295, Int.ofNat 5246593826709, Int.negSucc 1526800390604, Int.ofNat 1901379256186,
    Int.ofNat 3117097673630, Int.negSucc 2263112837324, Int.ofNat 5843409530086, Int.negSucc 4783530757271, Int.ofNat 4147884525821, Int.negSucc 3695425595262, Int.negSucc 899043107509, Int.ofNat 57702017939,
    Int.negSucc 4027131081697, Int.ofNat 2851365662574, Int.negSucc 1658729659310, Int.ofNat 2252449782982, Int.ofNat 1915718628608, Int.negSucc 373407728499, Int.ofNat 877425103042, Int.negSucc 2002818613300,
    Int.negSucc 913287622512, Int.negSucc 569952772200, Int.ofNat 620688709972, Int.ofNat 1776202778461, Int.negSucc 267212640799, Int.negSucc 840190516437, Int.negSucc 143734215941, Int.ofNat 218304517719,
    Int.ofNat 97378266766, Int.negSucc 33091428197, Int.negSucc 5891482707, Int.negSucc 7753371948, Int.ofNat 2104681579, Int.ofNat 281251065, Int.ofNat 138289177, Int.ofNat 7261705,
    Int.ofNat 377605, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2930951867273, Int.negSucc 5720994974688, Int.ofNat 5898005338086, Int.negSucc 5531136608886, Int.ofNat 5930164252272, Int.negSucc 5008844799994, Int.ofNat 5734783633699, Int.negSucc 3914388627517,
    Int.ofNat 4977640190678, Int.negSucc 2038201125275, Int.ofNat 3339299557039, Int.ofNat 556892452815, Int.ofNat 773963565088, Int.ofNat 3244548596070, Int.negSucc 2168624292783, Int.ofNat 4775701257820,
    Int.negSucc 4253538027237, Int.ofNat 3889594176084, Int.negSucc 4127454673753, Int.ofNat 657458967914, Int.negSucc 1554584427252, Int.negSucc 2597584885710, Int.ofNat 1721202792786, Int.negSucc 2845959573753,
    Int.ofNat 3019518627739, Int.negSucc 138353288405, Int.ofNat 1373116494509, Int.ofNat 1568548923443, Int.negSucc 1217686168136, Int.ofNat 277054892994, Int.negSucc 1806768051449, Int.negSucc 472548862452,
    Int.ofNat 177507538234, Int.ofNat 465805626972, Int.ofNat 1278822021190, Int.negSucc 279625145853, Int.negSucc 716470782975, Int.negSucc 119047582593, Int.ofNat 205281301635, Int.ofNat 94614821219,
    Int.negSucc 33091428197, Int.negSucc 6136153876, Int.negSucc 8160972528, Int.ofNat 2235531174, Int.ofNat 307007912, Int.ofNat 155040754, Int.ofNat 8324394, Int.ofNat 442074,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 196083639458, Int.ofNat 2801065678936, Int.negSucc 186513752225, Int.ofNat 2412763792563, Int.ofNat 423108702307, Int.ofNat 1596902847378, Int.ofNat 1388346630681, Int.ofNat 327723001055,
    Int.ofNat 2548731435736, Int.negSucc 1303363566811, Int.ofNat 3552364876484, Int.negSucc 2963874561085, Int.ofNat 3858819971827, Int.negSucc 4033875571194, Int.ofNat 2957289547377, Int.negSucc 3797384951320,
    Int.ofNat 846448276681, Int.negSucc 1959029455392, Int.negSucc 1518676221856, Int.ofNat 768452406229, Int.negSucc 2524955374110, Int.ofNat 2700158977195, Int.negSucc 1361923207953, Int.ofNat 2372091115028,
    Int.ofNat 598362989105, Int.ofNat 151266164078, Int.ofNat 1032923828605, Int.negSucc 1681732038072, Int.ofNat 24602369735, Int.negSucc 1206247632493, Int.negSucc 147033362734, Int.ofNat 621545876281,
    Int.ofNat 288979067063, Int.ofNat 798347039956, Int.negSucc 278213104318, Int.negSucc 561140220704, Int.negSucc 84332638197, Int.ofNat 181210442186, Int.ofNat 86796272382, Int.negSucc 32292454669,
    Int.negSucc 5891482707, Int.negSucc 8160972528, Int.ofNat 2280876509, Int.ofNat 320748936, Int.ofNat 166042778, Int.ofNat 9117193, Int.ofNat 494702, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1059399373184, Int.ofNat 2916453146394, Int.negSucc 2256334275740, Int.ofNat 3003577754575, Int.negSucc 2636375672173, Int.ofNat 3099153798342, Int.negSucc 3149475290560, Int.ofNat 3047920202813,
    Int.negSucc 3585564290622, Int.ofNat 2645421598216, Int.negSucc 3634846618908, Int.ofNat 1726993725941, Int.negSucc 2971039970296, Int.ofNat 331911840156, Int.negSucc 1459152433160, Int.negSucc 1134654300128,
    Int.ofNat 572145149573, Int.negSucc 1953654585008, Int.ofNat 2236669670032, Int.negSucc 1566947579174, Int.ofNat 2501999371774, Int.negSucc 271520553396, Int.ofNat 1094891419559, Int.ofNat 733693481745,
    Int.negSucc 866925036422, Int.ofNat 591708921953, Int.negSucc 1587880601273, Int.ofNat 48876313, Int.negSucc 504459559767, Int.ofNat 28479004588, Int.ofNat 752142860835, Int.ofNat 118177655338,
    Int.ofNat 409559065558, Int.negSucc 256075318421, Int.negSucc 400544594920, Int.negSucc 46968586509, Int.ofNat 149604990397, Int.ofNat 75206856444, Int.negSucc 30695584362, Int.negSucc 5202761185,
    Int.negSucc 7753371948, Int.ofNat 2235531174, Int.ofNat 320748936, Int.ofNat 169879623, Int.ofNat 9541249, Int.ofNat 529216, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 880329249853, Int.negSucc 3112962084068, Int.ofNat 1686665323672, Int.negSucc 3034496222977, Int.ofNat 1450551172802, Int.negSucc 2815753870748, Int.ofNat 1021172529391, Int.negSucc 2351109427899,
    Int.ofNat 385301436028, Int.negSucc 1538823579734, Int.negSucc 396874974297, Int.negSucc 368994025598, Int.negSucc 1140223452235, Int.ofNat 966983205484, Int.negSucc 1547163597784, Int.ofNat 2025668119183,
    Int.negSucc 1354614988932, Int.ofNat 2251238449299, Int.negSucc 594876152364, Int.ofNat 1368935415435, Int.ofNat 260212731312, Int.negSucc 181062067817, Int.ofNat 602813315277, Int.negSucc 1295652693981,
    Int.ofNat 343973986145, Int.negSucc 1088777407464, Int.ofNat 54409137738, Int.ofNat 43716287288, Int.ofNat 68262923872, Int.ofNat 656990439435, Int.negSucc 18465296659, Int.ofNat 146348998961,
    Int.negSucc 213923366426, Int.negSucc 257242578242, Int.negSucc 13754590428, Int.ofNat 114757841257, Int.ofNat 61599140885, Int.negSucc 28328063615, Int.negSucc 4193558092, Int.negSucc 6997194828,
    Int.ofNat 2104681579, Int.ofNat 307007912, Int.ofNat 166042778, Int.ofNat 9541249, Int.ofNat 541243, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 315072410486, Int.negSucc 339246599091, Int.negSucc 530085331728, Int.negSucc 459429791518, Int.negSucc 230209797660, Int.negSucc 679378263675, Int.ofNat 257917290335, Int.negSucc 948983812612,
    Int.ofNat 882007874283, Int.negSucc 1178551963376, Int.ofNat 1512403419287, Int.negSucc 1246400185809, Int.ofNat 1927543210342, Int.negSucc 1045424037086, Int.ofNat 1868143009893, Int.negSucc 569845047495,
    Int.ofNat 1192463557391, Int.ofNat 12728286109, Int.ofNat 79928920587, Int.ofNat 413258256709, Int.negSucc 907995091381, Int.ofNat 446309241578, Int.negSucc 1134289832767, Int.ofNat 238522591231,
    Int.negSucc 487653677808, Int.ofNat 82074788757, Int.ofNat 328647189845, Int.ofNat 22625416680, Int.ofNat 459256965034, Int.negSucc 103108640357, Int.ofNat 3202081473, Int.negSucc 159246701750,
    Int.negSucc 145379353097, Int.ofNat 10816382909, Int.ofNat 80867712667, Int.ofNat 47761818571, Int.negSucc 25277782224, Int.negSucc 3033109908, Int.negSucc 5996683662, Int.ofNat 1902945111,
    Int.ofNat 281251065, Int.ofNat 155040754, Int.ofNat 9117193, Int.ofNat 529216, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 505891050484, Int.ofNat 1389714931930, Int.negSucc 1017456505928, Int.ofNat 1463636788045, Int.negSucc 1023869138965, Int.ofNat 1577389921214, Int.negSucc 1000869087634, Int.ofNat 1660901468903,
    Int.negSucc 906019412024, Int.ofNat 1613154145285, Int.negSucc 702191975243, Int.ofNat 1329305119625, Int.negSucc 386562894524, Int.ofNat 761367127009, Int.negSucc 18516845528, Int.negSucc 1370238322,
    Int.ofNat 283872511832, Int.negSucc 693706177536, Int.ofNat 406448774134, Int.negSucc 970884612911, Int.ofNat 334577447267, Int.negSucc 665979370787, Int.ofNat 177795166841, Int.negSucc 30494999496,
    Int.ofNat 50634356506, Int.ofNat 380564154313, Int.negSucc 48484006240, Int.ofNat 261399245936, Int.negSucc 133809667794, Int.negSucc 50680931607, Int.negSucc 102672388749, Int.negSucc 69333728642,
    Int.ofNat 25227846376, Int.ofNat 51276147800, Int.ofNat 35143780300, Int.negSucc 21714937890, Int.negSucc 1894519714, Int.negSucc 4878078877, Int.ofNat 1651770220, Int.ofNat 246576011,
    Int.ofNat 138289177, Int.ofNat 8324394, Int.ofNat 494702, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 598899226272, Int.negSucc 600269227250, Int.ofNat 1170117358901, Int.negSucc 557756831432, Int.ofNat 1077951233790, Int.negSucc 467777791422, Int.ofNat 898172489283, Int.negSucc 325685944319,
    Int.ofNat 607460763481, Int.negSucc 136767286495, Int.ofNat 206697901250, Int.ofNat 73503242649, Int.negSucc 249552428019, Int.ofNat 256892751669, Int.negSucc 637994047626, Int.ofNat 357482315079,
    Int.negSucc 798002267848, Int.ofNat 344405231160, Int.negSucc 628415969815, Int.ofNat 239253991664, Int.negSucc 206713034495, Int.ofNat 102881389216, Int.ofNat 194450216296, Int.negSucc 15799029439,
    Int.ofNat 300209700326, Int.negSucc 100302998697, Int.ofNat 117816967332, Int.negSucc 122744228930, Int.negSucc 53446183787, Int.negSucc 53718473595, Int.negSucc 25398873979, Int.ofNat 30540743919,
    Int.ofNat 27997344289, Int.ofNat 24638593833, Int.negSucc 17884932678, Int.negSucc 917090018, Int.negSucc 3764017929, Int.ofNat 1375791090, Int.ofNat 206845940, Int.ofNat 117813625,
    Int.ofNat 7261705, Int.ofNat 442074, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 18165651944, Int.ofNat 88703530678, Int.negSucc 18415204189, Int.ofNat 19700827970, Int.ofNat 33384581150, Int.negSucc 112530277150, Int.ofNat 112183714669, Int.negSucc 291020118624,
    Int.ofNat 203877702691, Int.negSucc 479718579698, Int.ofNat 286079511741, Int.negSucc 620128105435, Int.ofNat 331712682467, Int.negSucc 642998728494, Int.ofNat 319176688778, Int.negSucc 502729328351,
    Int.ofNat 245458577820, Int.negSucc 224849941797, Int.ofNat 131887204337, Int.ofNat 72275279721, Int.ofNat 14101831515, Int.ofNat 231862190508, Int.negSucc 75749363922, Int.ofNat 185622207001,
    Int.negSucc 114852583291, Int.ofNat 37665816284, Int.negSucc 89050845507, Int.negSucc 36725498605, Int.negSucc 17945007054, Int.negSucc 5224946746, Int.ofNat 29333718691, Int.ofNat 11621828087,
    Int.ofNat 16559063437, Int.negSucc 14071337578, Int.negSucc 183194437, Int.negSucc 2752566655, Int.ofNat 1098963957, Int.ofNat 165991444, Int.ofNat 95850723, Int.ofNat 6051421,
    Int.ofNat 377605, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 238291384977, Int.ofNat 259703558371, Int.negSucc 485947506080, Int.ofNat 271039734006, Int.negSucc 508822027668, Int.ofNat 288693890357, Int.negSucc 529746242505, Int.ofNat 303072830687,
    Int.negSucc 524730002966, Int.ofNat 301642361773, Int.negSucc 467267822283, Int.ofNat 272629805817, Int.negSucc 341034920256, Int.ofNat 210606005738, Int.negSucc 157070389994, Int.ofNat 121584360014,
    Int.ofNat 35635891813, Int.ofNat 23733117798, Int.ofNat 163917954235, Int.negSucc 58309055467, Int.ofNat 176295551392, Int.negSucc 102492771783, Int.ofNat 93562979554, Int.negSucc 97405748124,
    Int.ofNat 4296918892, Int.negSucc 50763662151, Int.negSucc 19520844772, Int.ofNat 3666150542, Int.ofNat 554762257, Int.ofNat 24535969017, Int.ofNat 1555965754, Int.ofNat 10760632559,
    Int.negSucc 10542404209, Int.ofNat 286218742, Int.negSucc 1905491376, Int.ofNat 841298636, Int.ofNat 127392870, Int.ofNat 74455003, Int.ofNat 4816437, Int.ofNat 308249,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 131052121271, Int.negSucc 370168539491, Int.ofNat 259321098869, Int.negSucc 353916357975, Int.ofNat 249647996447, Int.negSucc 317587582555, Int.ofNat 229611727369, Int.negSucc 255906441851,
    Int.ofNat 195116080593, Int.negSucc 166868929313, Int.ofNat 143917987556, Int.negSucc 57817905493, Int.ofNat 78448832144, Int.ofNat 50406039414, Int.ofNat 7600928744, Int.ofNat 126777858889,
    Int.negSucc 54210851466, Int.ofNat 144904238123, Int.negSucc 91449822885, Int.ofNat 104196451336, Int.negSucc 94148273458, Int.ofNat 38819522886, Int.negSucc 64419174863, Int.negSucc 4553313539,
    Int.negSucc 19624991098, Int.negSucc 9017000497, Int.ofNat 13528416877, Int.negSucc 291989551, Int.ofNat 18577175277, Int.negSucc 3533258079, Int.ofNat 6834002476, Int.negSucc 7501401855,
    Int.ofNat 520117280, Int.negSucc 1246830644, Int.ofNat 616773644, Int.ofNat 93471290, Int.ofNat 55204568, Int.ofNat 3660492, Int.ofNat 240434, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44076637316, Int.ofNat 120546374711, Int.negSucc 79642968200, Int.ofNat 109821360305, Int.negSucc 54712334913, Int.ofNat 88331199576, Int.negSucc 15736736636, Int.ofNat 56675353716,
    Int.ofNat 31754450395, Int.ofNat 17208511565, Int.ofNat 77987296812, Int.negSucc 24957264235, Int.ofNat 109898183527, Int.negSucc 61885930414, Int.ofNat 115686108130, Int.negSucc 84454907357,
    Int.ofNat 92280826922, Int.negSucc 85793268727, Int.ofNat 50840768714, Int.negSucc 65410241185, Int.ofNat 12853230268, Int.negSucc 31709203699, Int.negSucc 5011648687, Int.negSucc 27087764,
    Int.negSucc 5002428936, Int.ofNat 15543153799, Int.negSucc 2741977568, Int.ofNat 13015703134, Int.negSucc 5233217256, Int.ofNat 4289119360, Int.negSucc 5057607205, Int.ofNat 576946760,
    Int.negSucc 769636692, Int.ofNat 432667778, Int.ofNat 65540880, Int.ofNat 39057098, Int.ofNat 2655651, Int.ofNat 179147, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5297513881, Int.ofNat 63857088605, Int.negSucc 14166768474, Int.ofNat 69904407894, Int.negSucc 24351552847, Int.ofNat 79963519874, Int.negSucc 39462962445, Int.ofNat 90100777952,
    Int.negSucc 56485038113, Int.ofNat 95117200381, Int.negSucc 71127469028, Int.ofNat 90132569274, Int.negSucc 78497999116, Int.ofNat 73112512856, Int.negSucc 74614630120, Int.ofNat 47199902784,
    Int.negSucc 58476878332, Int.ofNat 20584063498, Int.negSucc 33697911518, Int.ofNat 2229900770, Int.negSucc 8210627868, Int.negSucc 4566611720, Int.ofNat 9025730259, Int.negSucc 4532869743,
    Int.ofNat 13461772224, Int.negSucc 4405679706, Int.ofNat 8570725188, Int.negSucc 4997664517, Int.ofNat 2682326260, Int.negSucc 3224426611, Int.ofNat 523309055, Int.negSucc 446998752,
    Int.ofNat 290172654, Int.ofNat 43898331, Int.ofNat 26357624, Int.ofNat 1838527, Int.ofNat 127470, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 38970296576, Int.negSucc 65184142291, Int.ofNat 77587333310, Int.negSucc 66714902159, Int.ofNat 76056120824, Int.negSucc 68827460240, Int.ofNat 72119500040, Int.negSucc 69774351245,
    Int.ofNat 64361196183, Int.negSucc 67392200392, Int.ofNat 52067215056, Int.negSucc 59799770104, Int.ofNat 36144605713, Int.negSucc 46352454431, Int.ofNat 19439270720, Int.negSucc 28510701156,
    Int.ofNat 5779349245, Int.negSucc 9998782002, Int.negSucc 2182368056, Int.ofNat 4344429855, Int.negSucc 4817702208, Int.ofNat 10971302140, Int.negSucc 4931894922, Int.ofNat 10002224505,
    Int.negSucc 4726850522, Int.ofNat 5369775963, Int.negSucc 3925947190, Int.ofNat 1675082978, Int.negSucc 1940061145, Int.ofNat 417778165, Int.negSucc 243398916, Int.ofNat 185879248,
    Int.ofNat 28071068, Int.ofNat 16959247, Int.ofNat 1214122, Int.ofNat 86583, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27732717787, Int.ofNat 45134316994, Int.negSucc 54731905001, Int.ofNat 42852987298, Int.negSucc 52342947408, Int.ofNat 38235339570, Int.negSucc 47827166329, Int.ofNat 31359334461,
    Int.negSucc 40703288709, Int.ofNat 22719311520, Int.negSucc 30887588500, Int.ofNat 13414542440, Int.negSucc 19105688231, Int.ofNat 5006147114, Int.negSucc 7070849865, Int.negSucc 1065153093,
    Int.ofNat 2843853866, Int.negSucc 4237761030, Int.ofNat 8534878952, Int.negSucc 5121294496, Int.ofNat 9350583687, Int.negSucc 4854812380, Int.ofNat 6691134138, Int.negSucc 4060376125,
    Int.ofNat 3231781694, Int.negSucc 2707764642, Int.ofNat 1039235641, Int.negSucc 1099443761, Int.ofNat 302427864, Int.negSucc 123630124, Int.ofNat 113620969, Int.ofNat 17127351,
    Int.ofNat 10398903, Int.ofNat 764447, Int.ofNat 56118, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8389081194, Int.negSucc 25573491323, Int.ofNat 15991431513, Int.negSucc 23713665484, Int.ofNat 13717876498, Int.negSucc 20057024582, Int.ofNat 10235454058, Int.negSucc 14818723895,
    Int.ofNat 6041041331, Int.negSucc 8497999135, Int.ofNat 1821462022, Int.negSucc 1961350601, Int.negSucc 1693173252, Int.ofNat 3638412626, Int.negSucc 3978601511, Int.ofNat 7182232278,
    Int.negSucc 4928202540, Int.ofNat 8078591799, Int.negSucc 4832968456, Int.ofNat 6662748575, Int.negSucc 4098200494, Int.ofNat 4132717586, Int.negSucc 2981915025, Int.ofNat 1880266593,
    Int.negSucc 1683474686, Int.ofNat 633876490, Int.negSucc 585588438, Int.ofNat 201467422, Int.negSucc 58134844, Int.ofNat 66206705, Int.ofNat 9964539, Int.ofNat 6073068,
    Int.ofNat 458668, Int.ofNat 34691, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LHA_2_r3_e0_M : List (List Int) := bx_LHA_2_r3_e0_p0 ++ bx_LHA_2_r3_e0_p1 ++ bx_LHA_2_r3_e0_p2 ++ bx_LHA_2_r3_e0_p3 ++ bx_LHA_2_r3_e0_p4 ++ bx_LHA_2_r3_e0_p5 ++ bx_LHA_2_r3_e0_p6
private def bx_LHA_2_r3_e0 : List (List Int) × Nat := (bx_LHA_2_r3_e0_M, 303394898130)
private def bx_LHA_2_r3 : List (List (List Int) × Nat) := [bx_LHA_2_r3_e0]

private def bx_LHA_2_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0xbc680b61185aa7b9b 0xe6c82efae94c402269aa true 0x39a78568ff5510eb7a7c0b47c38826198a1e15ebf9946614278a9751900925ee1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048aaaf964dcb3360af703112391f1084ca9c743528354f984b4f6a7ab325bc5e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000723db7c1d402a186be8d7ea5e6ff8ddd45d3515d0fb90327ef89225a80f5aeb6880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009907e7c6ef4119bbca000ea4ecffc012026bdea905377910b9bed6a809bb688c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000244f9d7730f513fe4111898f75d6c5c30eb130fcbe371c6e0ce3cce16e860e30be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033ae923e37580786d057acc8e0b0df2dd126dc5586f9d79aa2439aaffd3b4be140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046ee442e28af25c5d16d942ed542f0dada0681eb384030521f0324676ad60768080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b3c707aa747f6fc02f77eff6464fc8a81dba8080035d6a9e1cd252d2e9f6fbe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471aeab8185c2904413417f7ee04bc0bdb30601c83b7965e87a467702f05520ec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007223c0b60363465eec2bcf0b17cf46f38cd28da20d4c78efe5f20fe96a9aa3080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a5f8ea44a7e49a9c7e0d09ab1941d1858debce43388496e87d0da0e24a564fb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000482e5973f83185ef9ad332775c5ea4230ad9eb2ad0634678e07e2a66ca4218800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001066a382275ee041ae8e4cdcab44dab3ca591951647a7ca648cd108d9c66216e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da06991eda41442115dcf0a53b9135c9d3b6ad35a8d8a9528429671e3a20180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045f4275ff76f220cfaca0fcb1f23105ff8713b82b7f40af01e016f8efab737800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085de6035abab95c93dbf2f41b3d0e5894995f374dbc475b9851b9afa247c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d61f73028fa95ade3e0b78b2349541ad1480dd1a69ee4c4404d4242fae54500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b181cd5a4beaf55a18e8518e7e11029135b80c70621fdaceb82c592d67b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4a85619ffe556d2508182efccfe5f1f68965abfac39a37dc301d111d3c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c21bcb208da9757f3e5b5b49bb528b024a4d4421fb43de2acabfb22d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033d840a60cba2e970b881f7b048619e217f08ed5bbf833bf0034046cd24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074bb8d75b3b10ae8980446bd46c1935a9a5a86ca751ca43e321367c5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000443d3aca9083fe3910abe48a5e13bdbabf2881a849a9ae469c9205f8f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a13a9075c3f85bdb9bb3718d3b1d97ce735d5b437edf35822f06c1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045f5d3250e0dab0238b49522170ff01b86f923f30014e90aedfcf7298000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac93423a69b89bc1d2fd4c83364d65e77982161ba009c73522d2e8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000386871692f2b138bbebe422863a07593f9d64a66a60c1f01330f3fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009042889e4f8e72b1e58208812fe933b9d59c73232254373b73d5d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002406482e668192b082a12cc004adfa0bd592bd07b98dbc7fc643b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e9b86f6c9a941265e3d9330203866c92af215bf786093d4b5dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001250c576b4819ab89480b8682d509b0d42817656c1b649a058300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c2b774a2a129014b8219233a92615cd9a408ae90d03c34d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076fcd5175f1e05c66e0aedaf719c8cf0a4cde67ba56ff7726000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013bb46dbd4e212fc6960fd9886d0d5a44abffaf00bd0f88ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026a1bd3f6fe5dcce1a001652a1586054b1219cef273a004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063f19a80aaa2ebace3473867a89c51344b64c5cc6c4b1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a04b1ea4ffa15677f962dcc5c15b929add5af1386fa62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001898a2987de6f0a4a8e6a2731bfc57b6d3d29227b2ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002110a2353db8dc9b3e4b3a75fb8abbb260b26ae912e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a9b0069cbf44c1240840029fca3950986b9b038a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005618bf2bd38492c6bd6a1d5ab83ad485836c669f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac3decbbc0f7ad4172f6e8992c261931d6697e9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae9857fccd71d1af7b53f170f4f5180fc0056d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a5d7c64b950ae871d8377dcfe740527c2824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f0d65245eeb2b931f2d9a495596033d80be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e42730be120ed9b47dc9d7fd95871273e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c922f2a94dd5bc1bcfe517d036cd453700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000167ce446f44acebc714fdddc50c94ed2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114696ff431d2bee920b9c5c5987726200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fdae2bb931d31538bb16d440d4b5c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b876588606b5d2137ef2bd480f7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ce89c80fb9f199b070cc55ffb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005daaabfd4485bda774d28f91380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000397fd04824a0d64c3af1002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a4da041e33c48634842860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154def546f3f9d96327c6 0x1cd3c2b47faa8875bd3e05a3e1c4130cc50f0af5fcca330a13c54ba8c80492f708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000257540078c2f900c8eed2f460db75813633a5e132b3974c5d9a5f63c55c93aa94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012af2d9aea73457bb8496278712502dd9c2aef668c243d868812d6f6e074be11e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019cccfa2d9b35369cc0d514f5c577e858d19d5f143c8c57964f634cad5152358b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037e26d15b2b80c05295b6f26ee3033b09491e1d4fba67b3635616b7a52c015a35000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051fb2d2e04fa4c39c0765b5a8fcbfaeb3fdcc9ec2b6160ecab24488e007df65b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c57b0d8325ec5cf587031af6c298504924966752110cf660377590a752a8c7a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076ef9547eeff719616b7c3f9ecd1866e3a1d9e44933ba5fcdf7c489008678aab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a336a0abf02ee5abcb7fc287bef7ddd1faf8b7bb71b5e68162c79804018175740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000603fbd0fbc6af9a6be3d3e3ecbbc50522220e08ed62188cb60ffe98f30ef47e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb50ccdbfc98f3ee6cf02f01dd042fd9c31247bf1087ad294a4277abce4817300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000309bbbfef60cfdaca8f47c51236ddf58579a5dfc4ced4695a1f9c638c23d4a5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d8b1b5220100cbd69d87aa8f156ae7bbd5e5af4526c11fe582b0e53fc8308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107343d02199130a625bae90c163fc5f6cbcbbad30713486eef3dea219aff50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fd37ab2ef7450fefdf0d50199a318d00766d115d170376a6959af0acd4b7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea83576ea167409d673a5f7b2d22c6844ab70770faf21370b2d5006a3daf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005380d49e39f0f19acee2273e4336713444c8fa91a368cd0d355e3211549f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adc5a0748226a6b6291b46aa45256a5df90bad3bd4a62f257d00067b94b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3f5baa918ce4a22a6772a33c19a21ab0ccda226e0d06f9d413b3cc24ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000167dd2b0d2be679fd3d7778e079a798867da5a34f6ac42416385b9081840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5a48aa46c904a1ab3e625465142122aa5e111a9fe768e9fc29c8d8ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000236df06cf4bb29caad2a2c27759ac4d2618f158bcd2be27c7daecde5d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011cf49334dd9e21c7c787f8fc09415a7cd8ddf79258117f1c684f2c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b070da2682cf252f412007e82ab43084d8931c8fec7d333045799b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102cf49299d8820e3f8e3425bb74b293a8f9249e64f72fdee87fb6ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028ab66e3b88274815351049b166e89b0f864b50f908df36d063213c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b993fb9ddebc805ad9c14f7f089ab6990e7fd7ccf4c67b526bfd20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e19bd438c60d3b7b10801660d3588cedb782624e928b46c8af74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069b13bc6014176a743428f337e11747abbb508440d91c0af56980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117fc5cd7fd99814b71ff7e6f3a353f3f81d9043760f30df21a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300208a34eed938ec1547b4156d1c3f99cbc3344e19f799ca200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fe6e99c4a0fd8e10dc683cce289f91857ae575880343ee2d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116e2b523595ff756cc576267f5cb9b684ae2883310ba2e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dce83f5610f0bf116b465724ca9f6254821c60dcd2765d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050f2b1a9a3c0822a412f5ea3045024acfc583a1845e6e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccc47ecaac1c1b2619ecb4323affaa9ef727c18faaaee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012bc7c224200752e5fe5208b46049eccf3d607d071f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c49a53152a4aa674b71a91fd73959f9e686948974c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036ff84df0b5d2a7bf4e5d2235a3f6264f30beb678800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075649be4cd3d7ca2cac82beef99d064bed35c47aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e9f83a0199bd6838475f20732c7cd97f53b4ecc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb34f37af9fa74346c64b849801b8df99d87fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1312de04ad724b671ddb8b03f8c83f496fa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ef526783ac5b4569d55b55a970cea0c83d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012fccad0dbaf0f3b0ad313bee33c163774c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018150de42185e8c191d60af5f8a200595f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001329683aba2f3f1ce8bdb069def901fc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013855c305ff1bba093d2e62ccce3f77400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8f2d4883a6f68ef4ade2bdff09438000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c25614884ea6054bc4c2761860bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000892d064b92a69c68705f01efdd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f6b90b9e356770a5b20e4c194000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036be990d6eb0d79d02d35fc90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b603ac8ce1b510d9409dee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a9f256875044614f8e3 0x4142670071268883d85d3b383cfd4d6b3f0ada72d5f5aaeaf409ed4f0d69896f64de1ab49ef8bd4f385099de6a2bc63507b2a93dc 0x1e294fb24939f0bfec2fb3218917e2e0db52fbfa14cf7bd83632c5ddafff308dc13498b2621f52fb552acf70ee1b600f91c18aca1,
  BSMonomPM.mk 56 0x11f35f4fe66359f30f 0xa6359ff2d7e2406394dd true 0xc2856b8c5e7d4f93040d323a526bdaa566f527b1c6667d5f13b60e7a981e8a62100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018545c8f4ebfef7244a730799680f18a66e8a8f126d5fc0db2ac3a4ac7fd8492dc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090f1f2b2d9b0f787bd7d41ed6d73f9809a687915cdcc47982e2b0eec67a2bce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cfe32e00fe7b133784881f1d758cab557f940c6dcc49b75d0c88b56d7996ac18c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000624a7f86e03857f98d0074c2f3dfa49df97d208712004524c80c94ae106d5f7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6ba6c8a62a2724ad4f34404ade11aa47527285f2f91221dc87ff031da7cc8c6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001335375274d1c451fdf32b8b9e41776c37be21ef897f36feca85413adad0fbac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9fffcc2bc76f4d1e289f16a2cd9caa34bc72e6b2558cf6c2972d243c6950426700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b66e796d798e6596c79ba8d669bf78b95c6ef7404be69f85e9de02e0253fa5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000969f5bbb59526484b7c30b93a2c971b82e6d688257f6ea052b6d5dcbedf124628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c9ddc02685c8d09ec32e36f3f1629ced7deaeb51f6224a05d86681c3862a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af3d6e95689f2fd5a2d55b78aad8282188248689d23388d4fac1b5cc899b115000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acd50dec71ba1913872c792f032fecfc91070b3ef949b05dc006f2afe4cc6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe47065aa1a86fbed189978ddcdccd7ed1a0fd1285a509493895efb76e0aeb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000395b16a6241f8cee52043ec32d5ff43647e8a40ab46733cffd061dade48da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000312fd8855fef5e173f2336e3ad20b32927d6473caa78a3ef3a7d8a7270c82f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5f33e544d9d55bc6e6dd6915c781e4fcc77448a088ce261af2cde1eaab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007086704f1b7eeb08403f017d949a8d3bcaafeaca5b2858b9250fae40b9230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002443e689a31ade266303c5970b83422ece54416ffd24fa50933f42a00ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c27d13595db0f49a0df522ba0fe09a4310f83a82019818c5fb0b4dd48120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000494fcd3c4b72812c444dc42c24d4d3452368a454ba74c4386c16a584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001021ef55c57fa21a6ed5139728edbc95a6240b37e657f09a2ade0e380a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000707f6a22d1c61f4d8323017cf212af87b719d532d4a59d1058a972a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a2f8bf23693274efdca0ba16ab74b979b467b9bf2c4b2cb0d662c3e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084c408c624cc2ef08351c3f6ed59192cdecb70fedd62240b351b01e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d715482edfe3e764c8ea9bf82107f0956b231ac51ade17047547164000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007997a62ff335b1c259322e0b9c3157e3e302ea93a5d0776f8b50100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088e98af177fab17e0ee440b99bf84a6cb98d0c81d15b12b1210f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056e59be1321be6d9f202c09af3adb5cc7008e13af3c296a4a09c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044db02aba3d31460714462aa848612bfda0f3b5a93260a62a060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003093daaaca39893f485166f825fa2e0a76f84d21e561832dc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5fc54165d44a700ae35738787896b19de1b04524d391ae250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153b68a5620e7a6e6e5c1206e379ee07860262feeee9a6a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000896d673573ee6b9d661a11365490f94603f14293ad39a1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073b3814ba76ecf80deab16f7990699d49faf0500b09762000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e83ff383202d5d1cb9794ba895085c4e62fd046a47f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8363f6749aaa93ef43ff0fb924451c33e99c3a91af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068a3c213dd82bc26fe73cadc488b6e7e08fa20b03bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062c1d448f576a9856d4482a2c546d552d24ab57110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa63bd8a948ee9163eec1ee7ceaba88aeeb43329c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f208de5db38738b03e112591546d0419bb7d0cd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb9a4948f5639bca7894772664839b3b33d68f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9f428a09cd00ecb358f4228555eb450db2d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e902cca685a46dfdb985d8713daf6b18f080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e3f6ad4a7d1d5d8227c7a8116216e68d08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295f991b0008d3c71592c9533727362b13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002372fdadb5d6b210a198feb5856b344fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb712867f079d7f41526b52c6b3932400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001870390b7f2ce3b35acf27691755cf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001224712b347b035ee0c9d30cffcc100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3b9ed2e83c62cfed28c7fb72400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d29b11a9fc5d6ce9f883ec58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d80e76ebf398eeb4cd037670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e86014127abc592cfe3c6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8c38c0c3f60c1ec3893 0x61bd5996c5eee557429fee373981d749343d65f93b953c7b16c36d921fd8132cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b5591f562359cfd5f992be885cde40fdc4dbc63533166fdc680f80d6ce82a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffd04c6a966ba26e2ecab3c121e55be28a499c9588a58f2404b9e5136fec30c2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b99fbbf4bb75432493c6740f5b61f0653017bae989a46acc25a7f2bec2c1f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c15f0d46b2bec9f2b4a393b1b622c04a616ca1402419bf85d7866e77ac94981f6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3538fbec03c568aec1276baf50737669180409045a3a133d2836118375dc428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010af8951e117eadc1d175676905cb4e1e6dc1e977853abc10c92533df239fa888e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018eac609a4f9cb4a17753d48ef26582df8a8b17af76e02357aad1183b84cff1d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdbf843f0e0a571b1853ad0e43ae6c283a502eb4c9af0175af9bf102dab774b2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a11ccad8c13b8d57cff0a2e36a789391d3015036a433499cbb39c1698872f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006309b7ac61b7bcda6dc5b581d97540826811f583c092d465ab8b0bfbe1f384e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010310e71a8b353fe63a2421f5ccc6277f35da24c69431cf40d68a5d1dded4f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffa12d9ea690d4e089e43e202f87d4ad4eaf9e0d4f173a24ed3659bfe34589400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068543a744e128b43b60a5cea9be5c140d5739d30c6fcd637c54b23ae6eeeb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007454f03ffc3349f005d2559c6139a8001a84468e5561e47e933b935956b73800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cdfc08d6a0ae9b26de49597c63b78d6ddffdfb84510f484f4aa8fa8e81db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001349278a27535bcff394f37ec62d23f631ee82a7510d27eab02e35792fd2f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b8198f13105c047c6c85c35db2121a7a2d1a7f6d7a0b0e2fe8b8998fea8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026427b1897ee35fdd65cacb00131739e08d8911bbb4d3322bad32022bbfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5b18abaea337b4f6110a0146e2197d994f80ff7a9424419d6cf7542e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d8b4702d8dfe1e4720e39b49a0a31b4503e8d435e6f552e0c5f4f4e580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177a5fab3f15972c7a4108cc6fcdb09cdef5fb1dcecf88890b554f11d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004396fb3908e143b36c89d4ad056b0bc1a41ae0863cf09faa694c691d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8d4d9a833fa6d65fe21adbf349d2aab55db4b1dc4d60f08749b3be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003da5519d2d05faa2bb7b4d54726daef9e8f5ea5dc84d77f10be9ec74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c5eefe2d382cd6bb6245ac3f356efd5f96fabb804021602d1561400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3047f592be6d0e1912b2437251809825e8deb42868c42062978a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a804a478f6308ae874787af87ac070ca66f957ec1b87bd3496f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018ff314313c4e6d0e60b04a2133e2f2060e394e4d8632f6ef4dd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bfa0eaaa1b72d63debfadf7840e358ab633ca80010e626b2d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2d8f8d13e3b518cbcfa9a563913ecb40890d30ca56ea224680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000847e5b2b0613f9eb98eb78b57b603336944d22e882d91511100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f301b2713bf7b0881800aed0b4d87f76eca173386372db70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003326705c21eb2168e2de2f24a486fff295991d48a01e74480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011977afb48db55c59172ba9cc684a8b6e443ef1ddf790d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f584524e1713dd7650ea7a59fae3fb8ac8f288e0c249c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d74835bda470b0b4c3bff9b671f4ff45eadc321f067000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c9336f3a9514fcea4f1c8d751a3cc6115203ab81700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a732b38ad6cb26a2b375159e23c20220c51f1ad43c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a03948cff4773721783155832280be3560005dd1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ef05d8307ef8a543c465967c2063cae73afdef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153b2d227979ddc5bdf9e444cd88ad50ad6a86500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023172398202bc3a4b85d3925771eb2fbd8fb320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000213bb17ef4d2f6839d75f595065f6f15fd0e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2f4c0f4a8d75f4f5f77e1e62198c4cc07800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025b52b20e42b86edeb4368259685a271c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000259df4f14abdc412c9c20e8ec0a720f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea835bf3bd18d2bce1d95702a2368d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d80489c1c2313292067fb1d3861b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012018f9d302155dccc2857c11c41d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c603186cd142b8a48ad7c65c23400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077ce2eda81ec0bd3b3811e2e540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000464e5ee6f78a2f058fd67eff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001669840fc011d4762998b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff363781e4d48b08198d 0xdb58552d7c0e01fdf9da62ff33963bc093849110dca5a98bfc786c5643816cd2d04999e25867c543e0eec581fe31b25f00ecc1369 0x65ca916485fcd40f46a0f87b5ecfee54958852dbe3607ccf17d55be00b62f9c3d52f60427f261cbdf20e36678c4d5ecc4f9e17e3d,
  BSMonomPM.mk 56 0x141e56c1314bd3adbb 0x6e74e249bc0da485d7ff true 0x8be599b900f0cf5d9d08da207057d46fb153ef68270d60106e23441388979bc30600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000828c01834b3e2b9fc08fff997da8b1ffcad75e82899fe3d844c6bdb8d911bfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c47adeed72fca2d9b0af075a5221becb5cab9afd482182cc1c0870d40bbf486d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125f81b8c1a0435e07a6a46270673c7f66cdc451f04a59732ef63bc607766ca40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118ff02513f3d38196235cfafbb6f0cff75e2ac85e6ab48a60782d340940980931c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006979dfdda00a93e576afa4ee0543b84cc21a6c131c93909e3542c8a0e70dd2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186efe4365fa6b6befe9baa775f77270e7c717c00ecd9b50ce9d85d31568dab74e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e72eb8ed6bbab98623736f26f68dff1ff09d792d7690226dd1f285d34d44d8b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012fa16fcac0e1299ecf42f52890381b6cbb8b7a1459644075bdee8ce8bb8c0d87c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102936098763931adfdf45ab440f148c717cc1fb856ec1877938761b053117d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000934d64ea222602011cd95e1c0e8b42a16f5f0f8bc9c4f17cf658f4ce2c45efbb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab02d5e00fb99bab7b186177f945f9c396325a9c52e30126e2a40bb7f3a81e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fefd678eb348689cd0dceaeda5f7d940037800b0d78aaa2b97119ede0440fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000491355bc53313f20866ca749fc9261250a2fd933317e10351494a8adcfc0e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afc8b7179fe00c46ba8d731fd5a7f8af9e8f0ae36251c8db679cb4fd701138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015647b1b15ccc30cdfa992b2c5d950be9a4fd2be4e49bf4e84a55dd5030f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5fee24b32c01f19728957f6064c072f944d9062bae9e373b9c6bc4d3ba6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047825f5d5caec84c3e38733ff3aac8ae010713ee2557a4520184984fde5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003abd16e8c198363b6761ae2afd10491b4ee1009cd25453e5589232e8ef060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afb09422a7866c47d6bd04bb2cdc515bbfa0ab3b8d9b11f639767e71e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059821cfa3a3b7718d29fa6bde58111e323e2379950f7a61cc568281903800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001442a30f82210fc3d287061a64f0ef7ac1750c66872f39f301a6cda2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006962ccf6a36c56c66ed89e82f56d0294e499c22608b392ed8967341800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c848082d7b5e1aa1085b399d9fa9f67a3d2f8d76d65867fffa2f9c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060d1f73ab57e4cfbc126768afdaeda233ce2d195abdaabdd0b2ce2da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef6c75372df7ebe58e48d28ae94065502d4d94eedbded8d165f130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045de7a454ade8394277a03df8403b6ca6d20a8e4c6686f973a873a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a204d5ff1dcff9c7791aa717e895a0543af4abc7c70358c5a8d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c161c77b660c80977bd0217afae292858f0b47eeef99d5bc9c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113377a4e9c61062222d302e0a174c22b005e41ae2c434cfce10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011dc09d55869c81edb49bee2ca40ec7e9528013f932acbef55800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d8cf4ac1104b3123d8d6c88b584aaada9a74d2b7d6006c8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065401b9b43ae6ff54cdc7040b415b12be36b54655679f08180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038c72240e163cf83d66583317c16818753e1f36e9ff25df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c352f7839f2f7f8dc2cffbc1a8bcdeada072d68fc29082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ae946604177048da838a7715823d653141b95c28062000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000625915709704ea2977e07c1a9467bc423070c290d1de800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043e6da33b67ae058ba31263af1eb90867b6b51df838000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a4b368a0229b7e565f59c3db97146d534e242e99c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6def13684d9aac7aa35251221800d850e27e64aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022aee89b62a246c1ff61a8fb8c9b0eafb43144d5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b623c9274a3d2cc1a7352cbec7ee1bf0f15a498000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003706540772b92801796dc8ba0988579822728200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c996942a6c84cc49b63d501b38c8b6610abe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041992730463d77eecf3582aed5f22fcfae280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003490d2162f02c3c9ea85db526442be6a520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039cdd750c4e58d0fb6dfd59388a4ec3a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bad0aa826632566bfcf6ad75140bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b6bb61f8763eb6475562f21ebe18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189ebddfc46ab992d39315e3204ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd4b1fb975385aaec85995cef1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089f24f7b46ac489dbe508e4bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003afa6745289d7f3483a393ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c0b2dbe0b8bda34be92040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093863aadf86dcecacfd5 0x115624c640901d9d2b5ae81181f25c648890bf6250da51e5166c650eb76848b53b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f453395cf6b0a5b4a2434bb1df263d82a23c80963fc85afb95a6a4f3452827d6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045a547bd6147fcc32647f6ee1bb3de65f410b06dc05e5e578bc2c4215e1322800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4f11bbfe010fb34392faa4e71f235b97c0c1809bc5dfce8069e496ad9c27f503a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000331f8c77239ca3e5b6fd5d69ce3d37becddc9ae8af8c53b7e376c05bf55e22800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000167e82f07d3ba32c18715baf2b34ce105e160f21a4f8b2dadc9e5d8c85603ba91c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac13df9bbd1224281be6eaa6a20d7fb77ab075d460ae3a373a3df0cffe46ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f8108745b5bf07ed2fa52c7bebcc01066248c8958cd43e2896b9152c9fdf92f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001070196af2d96a16f87027dee36099b96f7a4ae59f5b6d16a5a8465d34f2678e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df2622b54a014beb3e54ef78e2b9ab62b94d2fa314cef4e77d4eee794db9a87c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df1cd633a9e04b4b51ca325c97b902ea317476e38a55d36f1e94687ab03e48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058071fd6d1eac81d1618701f3a8d2e31f6317028a5563f3dc7307de8dd8a34ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007591d3c405b7f1edc511272eeecaf2e464b92361dca7dd9a0fa27816ab0e6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017eb44ae44555228242b60d80adf40cc30399c6a97cf5cedfd41a2bcb4eadd3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029555098625a97e4234a3479f26ddb90c7035b5984f1aad2933562a4706360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a9edbcd98f5bf9bf7432783d28b57cb4b6ff50f20024ac251e3b00cac5d3100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2d9f8178b8433d652fd110d6dd38b08100f3ea8966627b135346a2135100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac12a52f00d06136dbc80918314cae21d6186e76709b54456d28c9f152538000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d13d4bd4600e6eae8cf0be8ab4cebeb51c74ab83931b578d9fbb95a49c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012bc4ba334da512c0b8b75a76e343a286544189fa87a2ad6ec380e9efca800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dc4a248f14f36b20fd004084ff5fede53291faa489d4909968256c328000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190f12e92797aefaa9f90a11b463bc2cd1d7a59757d55d85c3536c32070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006360c0292255903310c534ed7da2f22a76f3a1a37265b3359c33c4dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a092c2c455e7e52ab5dd082d99af18c780d8fbbb847111945b55dec800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ab7370df0a1b657f312351ec958a749efabf9a15302a7ab0f4ac28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152f8b1e4da9df5206705728cd8eff314fd393735f3c8a49fe1f1d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000755fe60cf3398868fba7c8da985d9eea35dc15d5e646989dbe241000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9240e38bd122e775e3bb7269dde00f25824cf435106d9a471880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057745fd81c2dc5ee8c8ffe2f063027c51b94d8a2b49d4b68471800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dc7eabf2ffeca0578fc6f5275efa99e34c7768de8abb65180200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032e488b605dd83d5b2184fe3ce0ba2ac4e0e0cf831bed22df40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bcf8e5369d1a85accea63bb21acf39072712b0d9eef9e87ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171fe69c71da2676c5b326242e5ee41c06ba9ccb5dd79399800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc5a3c08106883568dd64acac487d5bf0e3f672aaafb510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082dd7e1c43d93650dd7e1c52a70d4143b3b53a2f8b16e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003655ba31a3694bdc2e6cd7ce01f96183837a5f1386a2980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023d150c9cf224fd8284d5e6b2e8b6ae88961a64041f68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a71d59bb10eba95e5cf3927dbabbc538738325ba16600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000784d4b2aff2c02a3624de7db23626675f871623e7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d75206b46ba12cfaca88a4382e0624af3c531dad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322f0c04500cf34a4b30ca6a129e1dc80f66758400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d3c1a40d15c5f06d2b638e5dd2abcd8923524e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024563f40e160dd380ba960c1e88b6fbad9aa2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e52536676e925f30affc3a356b6366e8558e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327df24b22e279bc56fc412700ad3d135b5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040076c79211813b41b19de593a12d58383000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003226d8affaf0423e0c39ba60faa7a13b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301a190619b8173a92205e8cb01268140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228aa0161af8bbec1db940698f18bf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197c59df13b7f0ab3cf8fd188e26600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9e2da8ac3dd0080480b71b3c2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008820ae8174ac9122e62946a0c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f66337fb693b868c80b844800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bf90a86178d6ae0a5bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a60978cdc8d667066271 0x91bc525ffa57da8eddfb5c163bd6bdbb0a727ca63145c98199dcf6076c4ffdb92a9de33012e34c5e51d766221ead1ccdbd5799d79 0x1390d42f3c7a8051fdec36482c372172f751facd53f7e19833225f8ab0be9a9e3914ee59764d4e75720a35f5ef19804cc67d047b31,
  BSMonomPM.mk 56 0x17a5b1de0c426b5e06 0x4b2c5d9c2a49aa3c2f06 true 0x13520c385551af40f94e211ae647431a51fb3724f70fe13ea14c6c89944acbe5eb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002767913c145ad8645cd7464c58941b0b645efe423997e67200d356767feb314da4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f5160f7f246266b5c10fb65f43fff1ec47eca6ca82e7b44e48ace13c2bf5700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce72416b75fbbd75b1c831ab953ec83764ebfaf42f376bbb9766b8cd5a91bffd460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062f9aae915b3766e79a187b4fdfabfaf5966b10948e7caf2afcaf562ad14e3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019fd6ed4476f86541b1be94ae5ec24da08e5b5d9c674cf81bd2be29236ddec313d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002129cd35e351d59348fc5851aab8c27377cecf21766cdf82aed7901eba2fef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae3f23e1b61a7eee5d2c08d3ca0a675d6c6b9a075457cb78674391b10403f31c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000442df4f56c31019035542909427a8d82c189402751492b28f24df6cfcdf382000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108de7668f2025d9edd8820642d80151b58152c511417f4b58d434987cac41a7300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047ca3086954f14c468ff45cd1952d9d507032a86d3566df0dbb5736eea5fe100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a000a9eef732413eb24dc485c065b2f021c1f66ff4b5f6e5d5454be2ff07f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cd4551217de48b038f097054b04537adb76623b28c97e060e2ef3bf7caa4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d3d17afcdcef9f452516e4b8c240ed295157deb327b0e913720f07a32fc18f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012214ae8599ad06dcf8895c67591b9b18fa82ede3b7584ac3517224de3f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca86e87463797dd03c5bb12b48589eafef8008bf9f8bb2fa9e1da4cb12ed8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005083d3cee87934b0c2dc206803915fa9cca5d72377234fb7fa2b40d26bc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d92fb94cbb108335133d975a9d0425b0adbf0fe9529149447c020b09bc8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff7fef5e2b77966b0671c0f2029b776cbda9ac5737c7b06f76c9208b6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180d847dee87489a313d0988d1795c6e64c56f779b38133fa4d62810f5880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254595495feb71492b0aaa42dff1144f32bae4edd231b69161a41d1a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020be19a4aab5fba0977f8b8df8d1e73ad39767040e953c141d422f05ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004157d36a6e0b4e42f39125536d354a8d9db58d4dab639b2b212f81d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a4bc15951a3d4c121a7cbcc83d68f9a225802d176b33deb204019e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000575acfa3c74bc8d025c145a9a2c46b117c51d43c7470ab4b9bc7f560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb882c796f8dd6deb46996e6fdfa37101345b17b7498c16bc90ddf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059fd696a2c95d87aff60c0ae1deedd20226594774993faf976e920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c00d437934b064430ac6fb5091e60696478620329ed9f59f1660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047e9c1078974e667520cf4b922b4d899dfb62f893df83e1d661c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a94db92c5ca48b1f61bf4f8f5b0f97945f614468eec179813e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb9bcf8950266c37f26763ffaa37297644f8d0ea55d006fdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ed9569d1b3812a9780cb2db5171c2749240eaaf61b33a64b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a71d11252a794d4348ef3bed9a3b3af0cf6d79ba82026300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141be55eb849f61c800c20e8edd07d9f33d65178437d2cc480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008230198b58f8148efea8c4e047bccca520a0b955bb0d580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000509b7313daf924d1713c57a2b233c6e8a5431364da75d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c017424e23df9eae8ee8171361d47dd3876c711f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb288282275a8ff073542e6671bcfcb6525b9dbe7c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085e95fa5151ef4819bba8167b154e2ff9299b023500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a76127cb35b54a9079b14aa822e96f5d78fbc8300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001668eca94d9de5ff0ffd6f8a30a63c970b26a4a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044b4ec112b912f978c90d209c8230d3e93dad340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c849814a71b5799481e080aff5d70322f324200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dfa1f471eb89506f8e2185d285690e827d7e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401fc0b5dbf32ac3ecce0c05940ad0f63bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e8c98cc04fbdcc1c9198880cb9e37cab80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040e6521e88a5d885229d83a427a2d9cf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440272f88614a5044c96b8b681dabcda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c042200852f17d2dccae4a8766be80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002124428e024a113ce5b6d1c92558400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001247b57ca614ab3d43b1f2ca0cd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009addf370acd208daf3ced82698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c699faa081f538162492c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e8bc1b8e6bf17e41d91620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063a706117041bc34c6cd 0x9ccb4df2c937fd3365852a4878e7de9b58b5eb52095de335f1dccaf44097854ce800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068a6142835da091f79149aa129b5c4229079b4829416bb5a65d7062bb8b693176200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184fd8a3700832d5a80207ee959e683c2d58f8d74dfbb81929c21f9ab48590400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001429ae4c982b8fa4e4e55b9908a5ab90ead735ca0baab33bf1c641047fc20d4ca480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109f9753273f1f2919432209a3c40109f5d786ee7fd0c4e0ba1e12abfdd11d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6a48880a9487a37084cbca28acbfb816313cceaa39f7e27613a6f13082bdfb6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000345f83b2ce4916d1713ff1651ea2817789ea6a56ccfe727c02b4de7edef19f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000165e5a978bca946f12b1bf464623a9644519a963882c7ad6ac39b38077c6ed4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b3a25eb3e5ab99d47ba1663f05539365c9a4ba1946c32d3976e2725001ab04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0174220609637016ca07ccd740f7e959de84ab72f196b1c5f72fd296165bee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c2bc6a3b7bdd4877a8f0a7bf8010f0ee73157e2f3f4dfea420f669062966d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a279a31d50e8b02c88680ec7b48162601d5d0f1f474161a72d572edf9aa24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df9b72afe7dc2122933fe3e1cc278ebbd882150359ad74ba4f8b220bc18e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d88d659722dc6d3eb10a90c73a6db049e3bfb6b3943c856ca41c1df5f6643c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fbbf58e3967ec25602806e81ab62af1d4cbfe5e20b7ee1d12467fc7d2b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c57be1f3cd672a5bc7432b27f334526d1e958f96631b9323024b254ae018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002551df68038269a062308cf5fb4c237feda33254719463dc504e43aa16b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ac3dd785b6c163aeef89e2e1d944ef7c2d0778832d8e2bc87de1adb7dbe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006541aebf2df07c96fb73c38930b6167d9ffd3d0fcd1f0016bed3eec15200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073eb561c42f197fff561ec3606cc42807896339ea8cad7a7af208c267b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc5f9376f196419bd86d0e7b99c07b4aaef84fe84fc4b3ef5dbb3291000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008af2e19fe8fe69c90591a5509938fc491db295dabcd96253e8f4e4718000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138630749c31ae2601a80e5a88e920a021c0b17f89b99dc6df3af4100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008207d790ca2a1e5aca6b354bc3e43ba8dab73738177131b6e1a2d392000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016e35eedc7dad26acdd5499d4a78e9f911e46fa6eb00393aae048a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f9e687b00c1b8392855d3e7ca26644fd472dda2e5f250d0deca2100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c112baae7b2c6e7f7243678d2a1983d467904e1041e9b12f304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000377382e91f04eea400b5ea078c5b5e9d0e5875ace19ee0191cc6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea0d9a63c20f3153807d851c57bcf0c413a3f04b519a38a29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196290796d60f78415540900fd7adf88cf741dfbf0e22b4eb18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080739f938d3e1e61289d7e2e41892fada5faa7abe1b922c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928ff9fc7a6e09134b03535a7a053f267df4ba91af332b73c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036d168f3fa2a4501f46b46d7aa00b926b98181fbbabbe7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029870a88f8380e30941f495aafb1b38e423b498be905f020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121cbf3075ffc6f70a63e97cf56cf992b48e61ecfa6bf20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092eb018345545f7939936ea92c4140b111ae685c8b36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049940ecb8099cdb3fb75f8ade98660ca6584b044f9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001923227184bbfb02b3eb7c0e9d40f7a02b49789eaac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e32ef6aa6a8440f25f522b2aab6474adcc095bdb200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034ad49b5d3c8d7bb7e79214b5a4afc06571c6caf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d409ba1d5f0efcb271910529eb6d57e69190b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005363c4a6509cac1cbee3f816f8d774fda91da8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037b71be08ceeb8d6e7d2c561852f333be7158000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006217fa6b2f9f719b968aa08703ec2453ff480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004395afad80426a5a295721e959be5a50300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053d4467beb28162a19e4c2d2a9931e6cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000386ac39e35fb8be02fabf744d34e92280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321b019326a27c580cf67868b00caa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6fd744cecc9043bb5f45085d42c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001356321158f5551e34809d759fb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093244104ed403abf160d49923c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f5a62bc305c2ee552eb6e660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f371a2fc6bdfdcdd75feee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071a1872610b3603e4633 0x15d586be3313b4eef6d0ad56286c3975d410d8887a31b7ef923143f9ae1c2f6913ca37474491d8998c8b9bd7c060a6b6df3fc505df 0xa369f6fa1ce20733f5b699b1f1d0dbb20f1574fbfd629197af60dcfb26652c95cebc26dcd767aa58567612127693bca4e17794341
]

private theorem bx_LHA_2_hne :
    (bsSlice 8 4 raw_sep_bH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LHA_2_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice 8 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_2_r0) = true := by decide +kernel

private theorem bx_LHA_2_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (8 + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_2_r1) = true := by decide +kernel

private theorem bx_LHA_2_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (8 + 2) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_2_r2) = true := by decide +kernel

private theorem bx_LHA_2_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice ((8 + 2) + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt bx_LHA_2_r3) = true := by decide +kernel

private theorem bx_LHA_2_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 8 4 raw_sep_bH_cH_2a_uvs) bx_LHA_2_pms = true := by decide +kernel

private theorem bx_LHA_2_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 18674717413737377 = true := by decide +kernel

private theorem bx_LHA_2_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 3474179733495449 = true := by decide +kernel

private theorem bx_LHA_2_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 3292622891287 = true := by decide +kernel

private theorem bx_LHA_2_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 180285249614 = true := by decide +kernel

private theorem bx_LHA_2_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 45578100543 = true := by decide +kernel

private theorem bx_LHA_2_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 5961156108 = true := by decide +kernel

private theorem bx_LHA_2_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 246087883 = true := by decide +kernel

private theorem bx_LHA_2_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 2272624 = true := by decide +kernel

private theorem bx_LHA_2_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 1880 = true := by decide +kernel

private theorem bx_LHA_2_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2.1 307 = true := by decide +kernel

private theorem bx_LHA_2_hj :
    bsCheckConv80JoinFast bx_LHA_2_pms ((bx_LHA_2_r0 ++ bx_LHA_2_r1) ++ (bx_LHA_2_r2 ++ bx_LHA_2_r3)) st_LHA_bxc2 (18674717413737377 + 3474179733495449) (3292622891287 + 180285249614) (45578100543 + 5961156108) (246087883 + 2272624) (1880 + 307) = true := by decide +kernel

theorem cert_LHA_bxc2 :
    bTube2DEq (fStageBCxChunk false 8 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_bxc2 = true :=
  cert_fStageBCxChunk_v10 false 8 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs lit_pURev_bpL_cH_2a
    bx_LHA_2_r0 bx_LHA_2_r1 bx_LHA_2_r2 bx_LHA_2_r3 bx_LHA_2_pms st_LHA_bxc2 18674717413737377 3474179733495449 3292622891287 180285249614 45578100543 5961156108 246087883 2272624 1880 307
    eq_pURev_bpL_cH_2a bx_LHA_2_hne bx_LHA_2_hp0 bx_LHA_2_hp1 bx_LHA_2_hp2 bx_LHA_2_hp3 bx_LHA_2_hpm bx_LHA_2_hs0 bx_LHA_2_hs1 bx_LHA_2_hs2 bx_LHA_2_hs3 bx_LHA_2_hs4 bx_LHA_2_hs5 bx_LHA_2_hs6 bx_LHA_2_hs7 bx_LHA_2_hs8 bx_LHA_2_hs9 bx_LHA_2_hj

end TruthMines.UnconditionalPrimeGaps
