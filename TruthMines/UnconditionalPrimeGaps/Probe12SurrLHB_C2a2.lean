import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc2_p0 : List (List Int) := [
  [
    Int.ofNat 72491224618418485, Int.negSucc 125113370537718257, Int.ofNat 77227654066898158, Int.negSucc 27233485984031525, Int.negSucc 3836565614492035, Int.ofNat 11840633835845958, Int.negSucc 6453439948758913, Int.negSucc 418137660137820,
    Int.ofNat 3039778764254979, Int.negSucc 2100102136862499, Int.ofNat 400590666789232, Int.ofNat 463214725003380, Int.negSucc 501090163231508, Int.ofNat 267833177539647, Int.negSucc 96181776685506, Int.ofNat 27625133675460,
    Int.negSucc 8093448138107, Int.ofNat 2129861538577, Int.negSucc 28873602174, Int.negSucc 247103985625, Int.ofNat 9130788083, Int.ofNat 81176192814, Int.negSucc 29273559337, Int.negSucc 7737730241,
    Int.ofNat 3080279040, Int.ofNat 6619189237, Int.ofNat 4473949469, Int.negSucc 16226277806, Int.ofNat 10460370379, Int.ofNat 307382693, Int.negSucc 14053388857, Int.ofNat 13047693015,
    Int.ofNat 1322887499, Int.negSucc 8113879204, Int.ofNat 12196681056, Int.negSucc 1397783212, Int.negSucc 16728019274, Int.ofNat 4633236997, Int.ofNat 13544861426, Int.negSucc 3139246489,
    Int.negSucc 8078502805, Int.ofNat 1126229073, Int.ofNat 3870130796, Int.negSucc 90179751, Int.negSucc 1559448647, Int.negSucc 202403954, Int.ofNat 520682374, Int.ofNat 181363926,
    Int.negSucc 124412249, Int.negSucc 88831418, Int.ofNat 9588622, Int.ofNat 24815184, Int.ofNat 6534211, Int.negSucc 2185977, Int.negSucc 2785595, Int.negSucc 758674,
    Int.ofNat 299434, Int.ofNat 182668, Int.ofNat 92288, Int.ofNat 2099, Int.negSucc 15796, Int.negSucc 3100, Int.negSucc 3863, Int.ofNat 829,
    Int.negSucc 172, Int.ofNat 243, Int.ofNat 10, Int.ofNat 23, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9009913334838202, Int.negSucc 21733845565762062, Int.ofNat 28874315281147238, Int.negSucc 31464566606017489, Int.ofNat 25289964512893145, Int.negSucc 13368325063510167, Int.ofNat 2419130784466235, Int.ofNat 3072446709927818,
    Int.negSucc 3357721229082744, Int.ofNat 1437526051511481, Int.ofNat 135028439408807, Int.negSucc 618852009742865, Int.ofNat 455539547778113, Int.negSucc 198105715184834, Int.ofNat 58988551545149, Int.negSucc 14829265920042,
    Int.ofNat 4487395475563, Int.negSucc 1090599046502, Int.negSucc 191407819140, Int.ofNat 208858587507, Int.ofNat 20966564395, Int.negSucc 53272350403, Int.negSucc 18184272549, Int.ofNat 52801098428,
    Int.negSucc 23207649090, Int.negSucc 7469947901, Int.ofNat 24834318921, Int.negSucc 27059117353, Int.ofNat 12830732320, Int.ofNat 7663040, Int.negSucc 23466681181, Int.ofNat 25147981898,
    Int.negSucc 277772446, Int.negSucc 14869218158, Int.ofNat 26153169197, Int.negSucc 4032934144, Int.negSucc 34435002625, Int.ofNat 10169827699, Int.ofNat 27613967861, Int.negSucc 6839035721,
    Int.negSucc 16431916537, Int.ofNat 2558759474, Int.ofNat 7877733961, Int.negSucc 334961036, Int.negSucc 3180772023, Int.negSucc 328726162, Int.ofNat 1061705088, Int.ofNat 327300163,
    Int.negSucc 248572601, Int.negSucc 165667309, Int.ofNat 13954146, Int.ofNat 49116269, Int.ofNat 15294678, Int.negSucc 5895726, Int.negSucc 5335231, Int.negSucc 1231618,
    Int.ofNat 346795, Int.ofNat 501031, Int.ofNat 140194, Int.ofNat 2328, Int.negSucc 19364, Int.negSucc 16494, Int.negSucc 1711, Int.negSucc 1066,
    Int.ofNat 721, Int.ofNat 128, Int.ofNat 125, Int.ofNat 19, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 134368098275422499, Int.ofNat 233007812474308563, Int.negSucc 146137022366382717, Int.ofNat 53535275307204707, Int.ofNat 6671938990582382, Int.negSucc 25014853607449034, Int.ofNat 16903583211166291, Int.negSucc 3506407637133867,
    Int.negSucc 3449629020676732, Int.ofNat 3586072512357934, Int.negSucc 1283075815179903, Int.negSucc 300247411077987, Int.ofNat 630638725404724, Int.negSucc 394667134957383, Int.ofNat 154108955720173, Int.negSucc 45098518082881,
    Int.ofNat 12708987156034, Int.negSucc 3627798991619, Int.ofNat 408328639456, Int.ofNat 282770394119, Int.negSucc 68068005163, Int.negSucc 66759371996, Int.ofNat 10473539562, Int.ofNat 52130031287,
    Int.negSucc 33581745412, Int.negSucc 4351728566, Int.ofNat 27237936271, Int.negSucc 28543806811, Int.ofNat 12510673498, Int.negSucc 220359025, Int.negSucc 22484955102, Int.ofNat 25250553423,
    Int.negSucc 1315684741, Int.negSucc 13979335157, Int.ofNat 26405420335, Int.negSucc 5500224368, Int.negSucc 34127677286, Int.ofNat 11520161903, Int.ofNat 27262905501, Int.negSucc 7734070508,
    Int.negSucc 16243094239, Int.ofNat 3026305911, Int.ofNat 7818046330, Int.negSucc 537582920, Int.negSucc 3176610830, Int.negSucc 254163086, Int.ofNat 1070643104, Int.ofNat 304861628,
    Int.negSucc 255451476, Int.negSucc 161134326, Int.ofNat 16743575, Int.ofNat 49108161, Int.ofNat 14642698, Int.negSucc 6261581, Int.negSucc 5262466, Int.negSucc 1136763,
    Int.ofNat 356579, Int.ofNat 503344, Int.ofNat 132349, Int.ofNat 432, Int.negSucc 19305, Int.negSucc 16597, Int.negSucc 1285, Int.negSucc 1178,
    Int.ofNat 801, Int.ofNat 94, Int.ofNat 133, Int.ofNat 15, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25633649715555718, Int.ofNat 59874470349721337, Int.negSucc 76185243574211827, Int.ofNat 81225718855241521, Int.negSucc 64975013294452369, Int.ofNat 34742804916921912, Int.negSucc 6866168790074282, Int.negSucc 7537238854706575,
    Int.ofNat 8812735279180002, Int.negSucc 4209109507865558, Int.ofNat 147385872619122, Int.ofNat 1296675353989311, Int.negSucc 1054328528365034, Int.ofNat 477197212402472, Int.negSucc 142813077882572, Int.ofNat 33772813553136,
    Int.negSucc 9744358411440, Int.ofNat 2687231155445, Int.ofNat 298965236005, Int.negSucc 560831976710, Int.ofNat 24641170593, Int.ofNat 163353994136, Int.negSucc 59681480941, Int.negSucc 14371794579,
    Int.ofNat 4783588442, Int.ofNat 15689798098, Int.ofNat 5796184869, Int.negSucc 32086522928, Int.ofNat 23327129044, Int.negSucc 2918413178, Int.negSucc 26066343490, Int.ofNat 28067998728,
    Int.negSucc 238329784, Int.negSucc 14607832673, Int.ofNat 25009374137, Int.negSucc 6500384301, Int.negSucc 32399164279, Int.ofNat 12876539801, Int.ofNat 25942549085, Int.negSucc 8717084847,
    Int.negSucc 15546800373, Int.ofNat 3536770342, Int.ofNat 7548840530, Int.negSucc 739266309, Int.negSucc 3106318281, Int.negSucc 199175824, Int.ofNat 1071214538, Int.ofNat 301426081,
    Int.negSucc 272686470, Int.negSucc 165282491, Int.ofNat 29648891, Int.ofNat 49078914, Int.ofNat 10501823, Int.negSucc 4961920, Int.negSucc 5450848, Int.negSucc 1301580,
    Int.ofNat 699662, Int.ofNat 335871, Int.ofNat 170772, Int.negSucc 1111, Int.negSucc 33611, Int.negSucc 4654, Int.negSucc 7545, Int.ofNat 1860,
    Int.negSucc 336, Int.ofNat 472, Int.ofNat 16, Int.ofNat 43, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 110503809150901734, Int.negSucc 193713536574391754, Int.ofNat 125653599239457855, Int.negSucc 48918057789337641, Int.negSucc 6641442809782014, Int.ofNat 29226977225205124, Int.negSucc 26158806156040738, Int.ofNat 13117294213923548,
    Int.negSucc 2330727183674221, Int.negSucc 2192395461256747, Int.ofNat 2283915663664729, Int.negSucc 1038681167414759, Int.ofNat 168727833693183, Int.ofNat 94996199132008, Int.negSucc 77987999306248, Int.ofNat 27162210144050,
    Int.negSucc 5944164886153, Int.ofNat 1675849251364, Int.negSucc 754080424455, Int.ofNat 120692485099, Int.ofNat 104953867446, Int.negSucc 46450432784, Int.negSucc 34592901150, Int.ofNat 52663404019,
    Int.negSucc 21869006882, Int.negSucc 2227383692, Int.ofNat 18434222404, Int.negSucc 27081659325, Int.ofNat 16998881192, Int.negSucc 5167693040, Int.negSucc 19982109311, Int.ofNat 27625524186,
    Int.negSucc 4977237190, Int.negSucc 11601487186, Int.ofNat 26876979831, Int.negSucc 10450944385, Int.negSucc 32341860074, Int.ofNat 16254611518, Int.ofNat 25455637018, Int.negSucc 10927920400,
    Int.negSucc 15272522166, Int.ofNat 4723169596, Int.ofNat 7489452767, Int.negSucc 1289233894, Int.negSucc 3128872270, Int.ofNat 30284842, Int.ofNat 1097213234, Int.ofNat 216562554,
    Int.negSucc 281225131, Int.negSucc 142519747, Int.ofNat 28289041, Int.ofNat 48571371, Int.ofNat 11629264, Int.negSucc 7450766, Int.negSucc 4905044, Int.negSucc 800163,
    Int.ofNat 399662, Int.ofNat 501709, Int.ofNat 108209, Int.negSucc 11263, Int.negSucc 17299, Int.negSucc 16338, Int.negSucc 729, Int.negSucc 814,
    Int.ofNat 680, Int.ofNat 142, Int.ofNat 100, Int.ofNat 18, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 34252791118561149, Int.negSucc 78726698099817007, Int.ofNat 98171386036126751, Int.negSucc 104244456918242730, Int.ofNat 84515089202127951, Int.negSucc 47044639272380936, Int.ofNat 11314306015589484, Int.ofNat 8515288852274367,
    Int.negSucc 11766572623036244, Int.ofNat 6688989153338458, Int.negSucc 1378057039949453, Int.negSucc 986226413656736, Int.ofNat 1102169422104945, Int.negSucc 556196867719816, Int.ofNat 174331509621047, Int.negSucc 38288678902188,
    Int.ofNat 9362401526156, Int.negSucc 3053920742478, Int.ofNat 161478515809, Int.ofNat 459900564804, Int.negSucc 97144592107, Int.negSucc 94673717259, Int.ofNat 26024471436, Int.ofNat 55269536674,
    Int.negSucc 42240690827, Int.ofNat 3001297827, Int.ofNat 20957392632, Int.negSucc 28000258759, Int.ofNat 17177922288, Int.negSucc 7603944139, Int.negSucc 16996208878, Int.ofNat 28397100629,
    Int.negSucc 7721658370, Int.negSucc 9318420926, Int.ofNat 26678103449, Int.negSucc 14184848943, Int.negSucc 30355645405, Int.ofNat 19641939156, Int.ofNat 23603260171, Int.negSucc 13180401873,
    Int.negSucc 14246662574, Int.ofNat 5917664162, Int.ofNat 7096036373, Int.negSucc 1817749171, Int.negSucc 3033265559, Int.ofNat 228736381, Int.ofNat 1098952137, Int.ofNat 155923870,
    Int.negSucc 298510819, Int.negSucc 129421596, Int.ofNat 38525334, Int.ofNat 47200917, Int.ofNat 8638607, Int.negSucc 7592895, Int.negSucc 4733106, Int.negSucc 667746,
    Int.ofNat 537282, Int.ofNat 450372, Int.ofNat 91690, Int.negSucc 9107, Int.negSucc 22312, Int.negSucc 13828, Int.negSucc 483, Int.negSucc 903,
    Int.ofNat 849, Int.ofNat 51, Int.ofNat 124, Int.ofNat 7, Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 84519977288561905, Int.ofNat 150736806027717834, Int.negSucc 103010101754419546, Int.ofNat 44141008204218075, Int.ofNat 5063117212494250, Int.negSucc 31149260750930905, Int.ofNat 33464428578346683, Int.negSucc 21707350509184928,
    Int.ofNat 7939647078477562, Int.ofNat 558763926564113, Int.negSucc 3014963023867815, Int.ofNat 2223987160083367, Int.negSucc 910546201322770, Int.ofNat 187394228089865, Int.ofNat 8717225634450, Int.negSucc 12727388755280,
    Int.ofNat 296191455306, Int.ofNat 326975415378, Int.ofNat 910212875373, Int.negSucc 528828375593, Int.negSucc 53724456682, Int.ofNat 148684320825, Int.negSucc 32330854929, Int.negSucc 12632979114,
    Int.negSucc 9047987165, Int.ofNat 24680499779, Int.negSucc 427223604, Int.negSucc 30456835916, Int.ofNat 26911219321, Int.negSucc 11804005912, Int.negSucc 17097901281, Int.ofNat 30587898616,
    Int.negSucc 9000793829, Int.negSucc 7742403799, Int.ofNat 24832315126, Int.negSucc 17586228633, Int.negSucc 26703581245, Int.ofNat 22882237528, Int.ofNat 20545609160, Int.negSucc 15386877224,
    Int.negSucc 12565746784, Int.ofNat 7108848462, Int.ofNat 6421400156, Int.negSucc 2351153329, Int.negSucc 2841543086, Int.ofNat 428020791, Int.ofNat 1078915986, Int.ofNat 97496381,
    Int.negSucc 317850629, Int.negSucc 117216312, Int.ofNat 53670577, Int.ofNat 44750978, Int.ofNat 3936499, Int.negSucc 6840428, Int.negSucc 4725709, Int.negSucc 553896,
    Int.ofNat 806899, Int.ofNat 287616, Int.ofNat 123217, Int.negSucc 19569, Int.negSucc 32039, Int.negSucc 3040, Int.negSucc 5937, Int.ofNat 2005,
    Int.negSucc 246, Int.ofNat 407, Int.ofNat 7, Int.ofNat 32, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 30525389358283584, Int.ofNat 71266636888845557, Int.negSucc 91549584360853127, Int.ofNat 100517476079182465, Int.negSucc 85129919650968721, Int.ofNat 51024297704256483, Int.negSucc 15747996831791178, Int.negSucc 6167408094846945,
    Int.ofNat 11999601120662621, Int.negSucc 8299796709615527, Int.ofNat 2948847957911598, Int.ofNat 89529243328093, Int.negSucc 777263296041142, Int.ofNat 485631311311560, Int.negSucc 161573778548696, Int.ofNat 29862319598973,
    Int.negSucc 4564704789565, Int.ofNat 2445689117499, Int.negSucc 764886572343, Int.negSucc 260881396038, Int.ofNat 219897268762, Int.ofNat 7765730615, Int.negSucc 58775062294, Int.ofNat 35723653891,
    Int.negSucc 15476782950, Int.ofNat 12356471867, Int.ofNat 435522396, Int.negSucc 23989367525, Int.ofNat 24662186356, Int.negSucc 16051541594, Int.negSucc 10226019410, Int.ofNat 29683336598,
    Int.negSucc 13881138700, Int.negSucc 3083648101, Int.ofNat 24248415559, Int.negSucc 22980098575, Int.negSucc 23163287384, Int.ofNat 27234246074, Int.ofNat 17303457140, Int.negSucc 18229175570,
    Int.negSucc 10742471946, Int.ofNat 8681585030, Int.ofNat 5684632845, Int.negSucc 3111547495, Int.negSucc 2626217321, Int.ofNat 755465237, Int.ofNat 1041678656, Int.negSucc 23612636,
    Int.negSucc 318646424, Int.negSucc 85069903, Int.ofNat 55891994, Int.ofNat 42633804, Int.ofNat 2659090, Int.negSucc 9001608, Int.negSucc 3750574, Int.negSucc 92208,
    Int.ofNat 565570, Int.ofNat 417786, Int.ofNat 50156, Int.negSucc 26963, Int.negSucc 17657, Int.negSucc 12333, Int.negSucc 25, Int.negSucc 103,
    Int.ofNat 513, Int.ofNat 162, Int.ofNat 58, Int.ofNat 16, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc2_p1 : List (List Int) := [
  [
    Int.ofNat 60841543161096982, Int.negSucc 111781146113631822, Int.ofNat 83549401403197668, Int.negSucc 43028753610502698, Int.ofNat 2093573590100659, Int.ofNat 25822282805520941, Int.negSucc 33791632241810720, Int.ofNat 25579692559623275,
    Int.negSucc 11655595079477520, Int.ofNat 1140183446812926, Int.ofNat 2990532851001476, Int.negSucc 2766587487837878, Int.ofNat 1321749041594316, Int.negSucc 350670396292865, Int.ofNat 28787899634687, Int.ofNat 4542003552532,
    Int.ofNat 5083389330222, Int.negSucc 3025730832328, Int.negSucc 641429721322, Int.ofNat 803667631049, Int.ofNat 12733003245, Int.negSucc 204729738141, Int.ofNat 34164879738, Int.ofNat 76477514006,
    Int.negSucc 51947016167, Int.ofNat 6936349478, Int.ofNat 8629117270, Int.negSucc 18704837133, Int.ofNat 19455939970, Int.negSucc 20156399612, Int.negSucc 1639912120, Int.ofNat 28230987159,
    Int.negSucc 18747098456, Int.ofNat 1693409873, Int.ofNat 22250616817, Int.negSucc 27863041409, Int.negSucc 17856508257, Int.ofNat 30943904129, Int.ofNat 12692551004, Int.negSucc 20637812615,
    Int.negSucc 8121103694, Int.ofNat 10042335887, Int.ofNat 4574215520, Int.negSucc 3784439036, Int.negSucc 2271282093, Int.ofNat 1048723045, Int.ofNat 970157249, Int.negSucc 133265874,
    Int.negSucc 321551564, Int.negSucc 53084705, Int.ofNat 64629809, Int.ofNat 36991769, Int.negSucc 497449, Int.negSucc 9137343, Int.negSucc 3299980, Int.ofNat 235015,
    Int.ofNat 602244, Int.ofNat 370098, Int.ofNat 21373, Int.negSucc 26325, Int.negSucc 18082, Int.negSucc 11902, Int.ofNat 1837, Int.negSucc 927,
    Int.ofNat 952, Int.negSucc 37, Int.ofNat 109, Int.negSucc 3, Int.ofNat 6, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 19404740234531748, Int.negSucc 47426431190361999, Int.ofNat 65788468156588837, Int.negSucc 77698251628819826, Int.ofNat 71413429821423436, Int.negSucc 48231507272590127, Int.ofNat 19974327865330432, Int.ofNat 897769437356941,
    Int.negSucc 9357282275832001, Int.ofNat 8427954623921098, Int.negSucc 4214118209135705, Int.ofNat 979815007326825, Int.ofNat 255821557985861, Int.negSucc 311322433275633, Int.ofNat 107579329845837, Int.negSucc 5939194176370,
    Int.negSucc 5086750294499, Int.negSucc 1671799196192, Int.ofNat 2203918082095, Int.negSucc 306905760806, Int.negSucc 344439094800, Int.ofNat 140533944737, Int.ofNat 50523130305, Int.negSucc 37288732083,
    Int.negSucc 27964469452, Int.ofNat 44903071187, Int.negSucc 15332746434, Int.negSucc 23587394759, Int.ofNat 28426916934, Int.negSucc 22208158969, Int.ofNat 387340032, Int.ofNat 26419144113,
    Int.negSucc 18963710912, Int.ofNat 5600339044, Int.ofNat 16127239677, Int.negSucc 31085386542, Int.negSucc 9261551657, Int.ofNat 33088983381, Int.ofNat 5913909634, Int.negSucc 22039323542,
    Int.negSucc 4312768488, Int.ofNat 10904208129, Int.ofNat 2912088782, Int.negSucc 4250987313, Int.negSucc 1695779742, Int.ofNat 1262848394, Int.ofNat 827899640, Int.negSucc 211964760,
    Int.negSucc 313638442, Int.negSucc 30783940, Int.ofNat 78505379, Int.ofNat 30947971, Int.negSucc 6776161, Int.negSucc 7352620, Int.negSucc 2946889, Int.ofNat 250775,
    Int.ofNat 916369, Int.ofNat 144723, Int.ofNat 54246, Int.negSucc 29633, Int.negSucc 31462, Int.ofNat 2202, Int.negSucc 4781, Int.ofNat 2327,
    Int.negSucc 267, Int.ofNat 328, Int.negSucc 9, Int.ofNat 21, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 41529820383817953, Int.ofNat 79588733974761342, Int.negSucc 67060025731438864, Int.ofNat 43234536387547770, Int.negSucc 12524517234553084, Int.negSucc 13979420351696106, Int.ofNat 26412625713316608, Int.negSucc 23653134352751030,
    Int.ofNat 12935238593534997, Int.negSucc 3013256002333516, Int.negSucc 1822828111262680, Int.ofNat 2343988086643754, Int.negSucc 1244471468212402, Int.ofNat 345112438769563, Int.negSucc 23566490224345, Int.negSucc 5165901915486,
    Int.negSucc 9931392168801, Int.ofNat 7031926942001, Int.negSucc 303172403242, Int.negSucc 1262141929999, Int.ofNat 383819724743, Int.ofNat 143759757204, Int.negSucc 109025211226, Int.ofNat 3839971673,
    Int.ofNat 8587899221, Int.ofNat 21603695399, Int.negSucc 27551879571, Int.negSucc 6416167783, Int.ofNat 25126142386, Int.negSucc 28343871292, Int.ofNat 10473685777, Int.ofNat 22577897785,
    Int.negSucc 23199738274, Int.ofNat 11029180258, Int.ofNat 11709880121, Int.negSucc 34045250236, Int.negSucc 1352238761, Int.ofNat 34337656102, Int.negSucc 599719110, Int.negSucc 22816830352,
    Int.negSucc 596778577, Int.ofNat 11546926388, Int.ofNat 1274800399, Int.negSucc 4722580086, Int.negSucc 1117753706, Int.ofNat 1547633804, Int.ofNat 667820861, Int.negSucc 350087390,
    Int.negSucc 280943778, Int.ofNat 17154622, Int.ofNat 73726417, Int.ofNat 23211950, Int.negSucc 7131225, Int.negSucc 8861092, Int.negSucc 1790880, Int.ofNat 848198,
    Int.ofNat 527227, Int.ofNat 264035, Int.negSucc 7751, Int.negSucc 44413, Int.negSucc 10231, Int.negSucc 8228, Int.ofNat 1092, Int.ofNat 388,
    Int.ofNat 302, Int.ofNat 152, Int.ofNat 14, Int.ofNat 13, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7486816703055861, Int.ofNat 20844278619481370, Int.negSucc 34683288403465626, Int.ofNat 47415087016913761, Int.negSucc 50264218696508509, Int.ofNat 40408502195181074, Int.negSucc 22633641223891590, Int.ofNat 5555875651089196,
    Int.ofNat 4458571097493006, Int.negSucc 6651448436629057, Int.ofNat 4454271452442274, Int.negSucc 1714635053095576, Int.ofNat 236266031796691, Int.ofNat 107023179334390, Int.negSucc 37842267527064, Int.negSucc 21451851859689,
    Int.ofNat 15208286573328, Int.ofNat 947626409814, Int.negSucc 3961476335225, Int.ofNat 1113937058935, Int.ofNat 468930327101, Int.negSucc 392422175368, Int.ofNat 29643129081, Int.ofNat 98147552411,
    Int.negSucc 55747703424, Int.ofNat 6978855425, Int.negSucc 7095356633, Int.ofNat 1030390415, Int.ofNat 11337090398, Int.negSucc 26601282373, Int.ofNat 21666388876, Int.ofNat 13647727575,
    Int.negSucc 24740333805, Int.ofNat 17670059949, Int.ofNat 4217307677, Int.negSucc 35633865538, Int.ofNat 8819027977, Int.ofNat 33684836622, Int.negSucc 8564794787, Int.negSucc 22243187284,
    Int.ofNat 3987623575, Int.ofNat 11485481539, Int.negSucc 836876254, Int.negSucc 4888796504, Int.negSucc 312047944, Int.ofNat 1711447952, Int.ofNat 419219568, Int.negSucc 442055774,
    Int.negSucc 227591478, Int.ofNat 51002749, Int.ofNat 71141932, Int.ofNat 15764459, Int.negSucc 10367882, Int.negSucc 8163252, Int.negSucc 663762, Int.ofNat 876719,
    Int.ofNat 500502, Int.ofNat 235328, Int.negSucc 62128, Int.negSucc 26881, Int.negSucc 11333, Int.negSucc 8507, Int.ofNat 3821, Int.negSucc 1084,
    Int.ofNat 947, Int.negSucc 127, Int.ofNat 88, Int.negSucc 11, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 26622678342484862, Int.negSucc 53494608125285102, Int.ofNat 51066420654181035, Int.negSucc 40435495443730660, Int.ofNat 21110063336162098, Int.ofNat 27615711866860, Int.negSucc 13974393626155009, Int.ofNat 16755020323901978,
    Int.negSucc 11490581774265684, Int.ofNat 4473642679788776, Int.negSucc 56426391323548, Int.negSucc 1167985021401484, Int.ofNat 766887290752805, Int.negSucc 212848605610244, Int.negSucc 3294487569894, Int.ofNat 8492468346218,
    Int.ofNat 12764609897871, Int.negSucc 10162075835319, Int.ofNat 1350843262601, Int.ofNat 1550822246716, Int.negSucc 772109245575, Int.negSucc 35465710232, Int.ofNat 184640313420, Int.negSucc 68840252968,
    Int.negSucc 33532437106, Int.ofNat 53287168814, Int.negSucc 34017053247, Int.negSucc 655287012, Int.ofNat 16828863260, Int.negSucc 25242380094, Int.ofNat 23593866789, Int.ofNat 7674025450,
    Int.negSucc 20662728701, Int.ofNat 19012333968, Int.negSucc 6302950522, Int.negSucc 31198122515, Int.ofNat 20304384129, Int.ofNat 28190858452, Int.negSucc 17077293430, Int.negSucc 18682751317,
    Int.ofNat 8844080719, Int.ofNat 9925925084, Int.negSucc 3095747788, Int.negSucc 4418456666, Int.ofNat 560243605, Int.ofNat 1642069667, Int.ofNat 155256884, Int.negSucc 465334255,
    Int.negSucc 181049464, Int.ofNat 75504251, Int.ofNat 75606536, Int.ofNat 3277975, Int.negSucc 14492164, Int.negSucc 4435402, Int.negSucc 742431, Int.ofNat 866973,
    Int.ofNat 776927, Int.negSucc 63418, Int.ofNat 8592, Int.negSucc 30919, Int.negSucc 24633, Int.ofNat 7209, Int.negSucc 3820, Int.ofNat 2303,
    Int.negSucc 323, Int.ofNat 228, Int.negSucc 19, Int.ofNat 10, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1216272332107744, Int.negSucc 506107843176266, Int.ofNat 8666305689790254, Int.negSucc 19353923609799680, Int.ofNat 27526730884584012, Int.negSucc 28343252853431474, Int.ofNat 21030877181071541, Int.negSucc 9829719976605886,
    Int.ofNat 599463872361779, Int.ofNat 3527807538091211, Int.negSucc 3401301670579330, Int.ofNat 1729824750554725, Int.negSucc 475276710461213, Int.ofNat 41289005525364, Int.negSucc 16652601549634, Int.ofNat 36951938056728,
    Int.negSucc 18726906900320, Int.negSucc 1420518253371, Int.ofNat 5061095910979, Int.negSucc 1553206311566, Int.negSucc 455015002649, Int.ofNat 446242791587, Int.negSucc 60493660583, Int.negSucc 78108804798,
    Int.ofNat 39505242230, Int.ofNat 20982639177, Int.negSucc 45801369820, Int.ofNat 19865821634, Int.ofNat 6507483651, Int.negSucc 22607393316, Int.ofNat 31994427944, Int.negSucc 3701950407,
    Int.negSucc 18975683060, Int.ofNat 22646921364, Int.negSucc 14166216237, Int.negSucc 26144990283, Int.ofNat 28813230199, Int.ofNat 21260422826, Int.negSucc 23396464887, Int.negSucc 14084291357,
    Int.ofNat 12568707843, Int.ofNat 7904179154, Int.negSucc 4938827755, Int.negSucc 3836885428, Int.ofNat 1350331050, Int.ofNat 1594212121, Int.negSucc 140354091, Int.negSucc 524462869,
    Int.negSucc 86240507, Int.ofNat 111426451, Int.ofNat 51697192, Int.negSucc 4020674, Int.negSucc 12046745, Int.negSucc 5443178, Int.ofNat 699809, Int.ofNat 1213997,
    Int.ofNat 246195, Int.ofNat 92981, Int.negSucc 48657, Int.negSucc 41922, Int.negSucc 761, Int.negSucc 3741, Int.ofNat 1358, Int.ofNat 648,
    Int.ofNat 29, Int.ofNat 137, Int.negSucc 19, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15189360453087276, Int.ofNat 31908273636805443, Int.negSucc 34083338844354689, Int.ofNat 32007273727633403, Int.negSucc 23104524588038244, Int.ofNat 9849104202824418, Int.ofNat 2048383147798278, Int.negSucc 8097793869351179,
    Int.ofNat 7966510629510793, Int.negSucc 4670641333924894, Int.ofNat 1539640284841026, Int.negSucc 31309825114743, Int.negSucc 208066004919029, Int.ofNat 51950251960027, Int.ofNat 28560156296395, Int.negSucc 9958363260061,
    Int.negSucc 12719010465522, Int.ofNat 10189808490668, Int.negSucc 1145351338901, Int.negSucc 1860814383106, Int.ofNat 947418046711, Int.negSucc 31436736966, Int.negSucc 145924030015, Int.ofNat 69848371379,
    Int.negSucc 1668365285, Int.negSucc 14372749955, Int.negSucc 19901419455, Int.ofNat 29324243170, Int.negSucc 9788290187, Int.negSucc 13247039850, Int.ofNat 34599424551, Int.negSucc 15209374397,
    Int.negSucc 11420813746, Int.ofNat 22076630315, Int.negSucc 23741474323, Int.negSucc 15934972430, Int.ofNat 36390361234, Int.ofNat 10235315248, Int.negSucc 28464446376, Int.negSucc 6914767592,
    Int.ofNat 15609583114, Int.ofNat 4507254079, Int.negSucc 6564754711, Int.negSucc 2599575292, Int.ofNat 2111271552, Int.ofNat 1261785877, Int.negSucc 438498791, Int.negSucc 476430704,
    Int.ofNat 1926417, Int.ofNat 119588122, Int.ofNat 36461198, Int.negSucc 11230291, Int.negSucc 12403004, Int.negSucc 3398431, Int.ofNat 1518511, Int.ofNat 926748,
    Int.ofNat 178209, Int.ofNat 83472, Int.negSucc 96362, Int.negSucc 16259, Int.negSucc 714, Int.negSucc 6101, Int.ofNat 4788, Int.negSucc 1364,
    Int.ofNat 827, Int.negSucc 180, Int.ofNat 67, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5406508257189573, Int.negSucc 10114975110566473, Int.ofNat 6936057371857904, Int.negSucc 15223963993170, Int.negSucc 8894519905123982, Int.ofNat 15232873482916508, Int.negSucc 15492339978214506, Int.ofNat 10374446083156170,
    Int.negSucc 3849206197544236, Int.negSucc 465023587693503, Int.ofNat 1700468045790004, Int.negSucc 1175966399580693, Int.ofNat 433130344704676, Int.negSucc 92072248016075, Int.ofNat 37517605192824, Int.negSucc 36256210943576,
    Int.ofNat 15613119106012, Int.ofNat 2365776384508, Int.negSucc 4809473752711, Int.ofNat 1119622712084, Int.ofNat 657436732293, Int.negSucc 452877629224, Int.ofNat 78935770536, Int.ofNat 20454228920,
    Int.negSucc 27549130546, Int.ofNat 12618890068, Int.negSucc 18624089951, Int.ofNat 25084062085, Int.negSucc 15320525079, Int.negSucc 2446841885, Int.ofNat 30833651111, Int.negSucc 22709560824,
    Int.negSucc 2490248069, Int.ofNat 15794838719, Int.negSucc 29721146155, Int.negSucc 932033515, Int.ofNat 38797840187, Int.negSucc 4002661643, Int.negSucc 29581994661, Int.ofNat 2164412174,
    Int.ofNat 16513649822, Int.ofNat 84533305, Int.negSucc 7293757822, Int.negSucc 871249754, Int.ofNat 2569947805, Int.ofNat 725821047, Int.negSucc 654791829, Int.negSucc 360257783,
    Int.ofNat 71714155, Int.ofNat 113676358, Int.ofNat 24677981, Int.negSucc 19932335, Int.negSucc 11980894, Int.ofNat 544480, Int.ofNat 996068, Int.ofNat 682771,
    Int.ofNat 402443, Int.negSucc 184102, Int.negSucc 12871, Int.negSucc 12934, Int.negSucc 16019, Int.ofNat 9166, Int.negSucc 2884, Int.ofNat 1664,
    Int.negSucc 267, Int.ofNat 108, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p2 : List (List Int) := [
  [
    Int.ofNat 6808589290368175, Int.negSucc 14925418933994753, Int.ofNat 17912871376602254, Int.negSucc 20146232874668130, Int.ofNat 19012756519268502, Int.negSucc 13656815867710228, Int.ofNat 5975719884609089, Int.ofNat 625872509895111,
    Int.negSucc 3797067887578116, Int.ofNat 3689287719831699, Int.negSucc 2133209902859542, Int.ofNat 795663590624652, Int.negSucc 201715112584847, Int.ofNat 69551697891750, Int.negSucc 44636536452955, Int.ofNat 11859081739911,
    Int.ofNat 9104314184928, Int.negSucc 7660103420077, Int.ofNat 375731429940, Int.ofNat 1780328449105, Int.negSucc 661502404865, Int.negSucc 137391989079, Int.ofNat 184383796698, Int.negSucc 92558911656,
    Int.ofNat 21606877658, Int.ofNat 15904763877, Int.negSucc 28484062985, Int.ofNat 24248048798, Int.negSucc 17015073402, Int.ofNat 12114927005, Int.ofNat 20685003247, Int.negSucc 30984713629,
    Int.ofNat 8367197955, Int.ofNat 9087171782, Int.negSucc 31687285994, Int.ofNat 13803077967, Int.ofNat 35162636168, Int.negSucc 17664722832, Int.negSucc 25953057936, Int.ofNat 10911758779,
    Int.ofNat 14765623498, Int.negSucc 4264319803, Int.negSucc 6875947892, Int.ofNat 878742486, Int.ofNat 2646691767, Int.ofNat 165680764, Int.negSucc 791047441, Int.negSucc 233589994,
    Int.ofNat 148945216, Int.ofNat 100898104, Int.negSucc 2331376, Int.negSucc 21380729, Int.negSucc 6976210, Int.ofNat 511654, Int.ofNat 1455718, Int.ofNat 758884,
    Int.negSucc 7971, Int.negSucc 74370, Int.negSucc 20457, Int.negSucc 27526, Int.ofNat 3347, Int.ofNat 1634, Int.negSucc 593, Int.ofNat 1184,
    Int.negSucc 362, Int.ofNat 174, Int.negSucc 48, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5769143183866434, Int.ofNat 12117975974484318, Int.negSucc 12405216027215207, Int.ofNat 9780629416670956, Int.negSucc 3688190783452952, Int.negSucc 3270902721599087, Int.ofNat 7528213484876575, Int.negSucc 7581750043156414,
    Int.ofNat 4828094440640080, Int.negSucc 1818996013796068, Int.ofNat 117541701527299, Int.ofNat 295723121331527, Int.negSucc 172643576591189, Int.ofNat 50257345206975, Int.negSucc 26690151246611, Int.ofNat 25143141078034,
    Int.negSucc 10613899569577, Int.negSucc 1886555129487, Int.ofNat 3239987049995, Int.negSucc 406970753210, Int.negSucc 599391753410, Int.ofNat 197498089189, Int.ofNat 46466641322, Int.negSucc 45018013902,
    Int.ofNat 43180309250, Int.negSucc 40880721940, Int.negSucc 4595700333, Int.ofNat 37010734952, Int.negSucc 27304525595, Int.ofNat 18599887398, Int.ofNat 10275591949, Int.negSucc 30573419596,
    Int.ofNat 15783600806, Int.negSucc 1908373390, Int.negSucc 25848966581, Int.ofNat 28107926731, Int.ofNat 23442660035, Int.negSucc 29332350905, Int.negSucc 16631065081, Int.ofNat 18198188830,
    Int.ofNat 9940278389, Int.negSucc 7995144055, Int.negSucc 5109377059, Int.ofNat 2483501896, Int.ofNat 2235325163, Int.negSucc 401967338, Int.negSucc 786857621, Int.negSucc 81932697,
    Int.ofNat 198812947, Int.ofNat 74446937, Int.negSucc 27252156, Int.negSucc 18207647, Int.negSucc 2058537, Int.negSucc 39683, Int.ofNat 2092483, Int.ofNat 500555,
    Int.negSucc 322856, Int.ofNat 112060, Int.negSucc 97760, Int.negSucc 5896, Int.ofNat 14475, Int.negSucc 9930, Int.ofNat 6462, Int.negSucc 2213,
    Int.ofNat 858, Int.negSucc 230, Int.ofNat 60, Int.negSucc 12, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1553582560832441, Int.ofNat 3424421907954505, Int.negSucc 4787114508488991, Int.ofNat 7459768387522635, Int.negSucc 10190441249735852, Int.ofNat 10770880273080641, Int.negSucc 8197409037960335, Int.ofNat 3815462810848723,
    Int.negSucc 73242278806073, Int.negSucc 1594255882277861, Int.ofNat 1510089750894752, Int.negSucc 820356585264173, Int.ofNat 313287034240913, Int.negSucc 111533370725395, Int.ofNat 48470611287575, Int.negSucc 14179250118586,
    Int.negSucc 4189457119316, Int.ofNat 4937444782648, Int.negSucc 277494197691, Int.negSucc 1042912273319, Int.ofNat 187233586182, Int.ofNat 164336700757, Int.negSucc 10864206905, Int.negSucc 42290460546,
    Int.ofNat 7544490901, Int.negSucc 26597114653, Int.ofNat 29859048690, Int.ofNat 12837581002, Int.negSucc 29969685918, Int.ofNat 31346452044, Int.negSucc 6927455321, Int.negSucc 25285195693,
    Int.ofNat 23517443076, Int.negSucc 14095121236, Int.negSucc 16661461107, Int.ofNat 38551631381, Int.ofNat 8103151047, Int.negSucc 36409460493, Int.negSucc 4785480819, Int.ofNat 22679796765,
    Int.ofNat 3708944851, Int.negSucc 10651423457, Int.negSucc 2671929711, Int.ofNat 3898795637, Int.ofNat 1535963458, Int.negSucc 1054316485, Int.negSucc 656523336, Int.ofNat 162901456,
    Int.ofNat 183018944, Int.ofNat 11880555, Int.negSucc 20275981, Int.negSucc 15772232, Int.negSucc 4292607, Int.ofNat 4868426, Int.ofNat 699045, Int.negSucc 319165,
    Int.ofNat 370525, Int.negSucc 264431, Int.ofNat 6026, Int.ofNat 19903, Int.negSucc 21553, Int.ofNat 13471, Int.negSucc 4352, Int.ofNat 1584,
    Int.negSucc 329, Int.ofNat 64, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4112223379768308, Int.negSucc 8821712536551799, Int.ofNat 9901880454866849, Int.negSucc 9889121606865858, Int.ofNat 7650405365949634, Int.negSucc 3564514178982858, Int.negSucc 621331879277673, Int.ofNat 3120019714885834,
    Int.negSucc 3408411178731804, Int.ofNat 2326790276053707, Int.negSucc 1091764290272363, Int.ofNat 356570240966755, Int.negSucc 91316904869449, Int.ofNat 25734062118893, Int.negSucc 471849062299, Int.negSucc 10657891501945,
    Int.ofNat 6634152334749, Int.ofNat 240437108800, Int.negSucc 1614915212874, Int.ofNat 287476958610, Int.ofNat 102649945358, Int.ofNat 127836172572, Int.negSucc 56442219461, Int.negSucc 104655863968,
    Int.ofNat 60902863053, Int.ofNat 5792970183, Int.ofNat 12095832387, Int.negSucc 13025136967, Int.negSucc 9573307461, Int.ofNat 35161175892, Int.negSucc 25805875048, Int.negSucc 13004540226,
    Int.ofNat 22458442657, Int.negSucc 23667826237, Int.ofNat 2090406377, Int.ofNat 40385613994, Int.negSucc 14129300240, Int.negSucc 35147186727, Int.ofNat 11429780246, Int.ofNat 21834194840,
    Int.negSucc 5119449953, Int.negSucc 10664273474, Int.ofNat 1172449728, Int.ofNat 4195007487, Int.ofNat 181253393, Int.negSucc 1262054893, Int.negSucc 297788737, Int.ofNat 233525214,
    Int.ofNat 138446481, Int.ofNat 2156062, Int.negSucc 37230246, Int.negSucc 13189854, Int.ofNat 5718820, Int.ofNat 1513574, Int.ofNat 134867, Int.ofNat 586779,
    Int.negSucc 347192, Int.negSucc 39629, Int.ofNat 31983, Int.negSucc 33915, Int.ofNat 15262, Int.negSucc 1648, Int.negSucc 255, Int.ofNat 819,
    Int.negSucc 389, Int.ofNat 153, Int.negSucc 46, Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 927630310997114, Int.ofNat 2063060304409035, Int.negSucc 1933954396736967, Int.ofNat 260817971564537, Int.ofNat 2811247996097971, Int.negSucc 5520305477335571, Int.ofNat 6117829471161893, Int.negSucc 4484934382399560,
    Int.ofNat 2023815145829807, Int.negSucc 221462017130984, Int.negSucc 445679363303516, Int.ofNat 395966798120981, Int.negSucc 190644120809260, Int.ofNat 73974766068604, Int.negSucc 32544602892943, Int.ofNat 11915520313325,
    Int.ofNat 473997582366, Int.negSucc 2791275202862, Int.ofNat 706887960650, Int.ofNat 186801065318, Int.negSucc 17092655200, Int.ofNat 114443144040, Int.negSucc 254987157100, Int.ofNat 66714920498,
    Int.ofNat 112167329881, Int.negSucc 78403381614, Int.ofNat 12651035913, Int.ofNat 3204093291, Int.ofNat 2820161297, Int.ofNat 19805663237, Int.negSucc 36666224461, Int.ofNat 3087455175,
    Int.ofNat 16445748630, Int.negSucc 23783551463, Int.ofNat 19509928957, Int.ofNat 27795038085, Int.negSucc 31892882960, Int.negSucc 21877411387, Int.ofNat 23768520654, Int.ofNat 13777634756,
    Int.negSucc 11779740540, Int.negSucc 7293422440, Int.ofNat 4082151388, Int.ofNat 3245452051, Int.negSucc 825216285, Int.negSucc 1159426694, Int.negSucc 53244421, Int.ofNat 303412216,
    Int.ofNat 109596113, Int.negSucc 50611658, Int.negSucc 36378591, Int.ofNat 4175597, Int.ofNat 2730571, Int.ofNat 326941, Int.ofNat 1463971, Int.negSucc 431437,
    Int.negSucc 204515, Int.ofNat 114915, Int.negSucc 84184, Int.ofNat 20690, Int.ofNat 5502, Int.negSucc 5710, Int.ofNat 4017, Int.negSucc 1598,
    Int.ofNat 553, Int.negSucc 153, Int.ofNat 36, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2226058334661355, Int.ofNat 4771196848819651, Int.negSucc 5661275406314796, Int.ofNat 6695115859563848, Int.negSucc 6952305452759717, Int.ofNat 5645817953447083, Int.negSucc 2999906730719348, Int.ofNat 246017961694178,
    Int.ofNat 1397727232342913, Int.negSucc 1655344366180365, Int.ofNat 1124884466424491, Int.negSucc 529591763509961, Int.ofNat 188069675247889, Int.negSucc 57444100823813, Int.ofNat 14215145521599, Int.ofNat 1412417314468,
    Int.negSucc 3678881485668, Int.ofNat 944958281285, Int.ofNat 460029588007, Int.negSucc 381357522625, Int.ofNat 342018300106, Int.negSucc 263075231641, Int.negSucc 111894976279, Int.ofNat 286118174710,
    Int.negSucc 88960959622, Int.negSucc 94607754226, Int.ofNat 90973136922, Int.negSucc 13939348480, Int.negSucc 4268723936, Int.ofNat 4856078789, Int.negSucc 34012194958, Int.ofNat 22886626220,
    Int.ofNat 4613079158, Int.negSucc 22498017087, Int.ofNat 32267292446, Int.ofNat 11233990357, Int.negSucc 41122897550, Int.negSucc 5121985673, Int.ofNat 29679189875, Int.ofNat 3640521879,
    Int.negSucc 15364721730, Int.negSucc 2972229501, Int.ofNat 6073487219, Int.ofNat 1960827953, Int.negSucc 1795044055, Int.negSucc 955446255, Int.ofNat 348073536, Int.ofNat 320334420,
    Int.negSucc 24262030, Int.negSucc 59929332, Int.negSucc 7084369, Int.negSucc 709168, Int.ofNat 2787868, Int.ofNat 2777903, Int.negSucc 771287, Int.negSucc 137981,
    Int.ofNat 102298, Int.negSucc 133472, Int.ofNat 29802, Int.ofNat 5594, Int.negSucc 5665, Int.ofNat 4206, Int.negSucc 1089, Int.ofNat 184,
    Int.ofNat 46, Int.negSucc 44, Int.ofNat 19, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1882520116962322, Int.negSucc 4153935321955237, Int.ofNat 4659561911820100, Int.negSucc 4025726892241627, Int.ofNat 1800959187793242, Int.ofNat 1074437600191520, Int.negSucc 3071829473095934, Int.ofNat 3375833568724392,
    Int.negSucc 2386954628596541, Int.ofNat 1115592880375154, Int.negSucc 280500574416140, Int.negSucc 26453839498582, Int.ofNat 57844437253313, Int.negSucc 31967075432555, Int.ofNat 16670534168432, Int.negSucc 7717807639727,
    Int.ofNat 957468028699, Int.ofNat 1382544676961, Int.negSucc 852575237560, Int.ofNat 292461316808, Int.negSucc 45826585735, Int.negSucc 295297485564, Int.ofNat 336790079562, Int.ofNat 13067163559,
    Int.negSucc 226414365430, Int.ofNat 111415830376, Int.ofNat 69275695570, Int.negSucc 83342087336, Int.ofNat 22077468154, Int.ofNat 873625111, Int.negSucc 25641162319, Int.ofNat 29021882272,
    Int.negSucc 12500099383, Int.negSucc 6408426650, Int.ofNat 39230525000, Int.negSucc 15920794354, Int.negSucc 40318106352, Int.ofNat 18033022718, Int.ofNat 27838429938, Int.negSucc 10300807073,
    Int.negSucc 14851912637, Int.ofNat 3594451587, Int.ofNat 6387890426, Int.negSucc 551924745, Int.negSucc 2168034420, Int.negSucc 183333640, Int.ofNat 522266534, Int.ofNat 149883594,
    Int.negSucc 62530703, Int.negSucc 47134617, Int.negSucc 5810600, Int.ofNat 6878094, Int.ofNat 2586059, Int.ofNat 407788, Int.negSucc 199328, Int.negSucc 193902,
    Int.ofNat 47553, Int.negSucc 81701, Int.ofNat 30509, Int.ofNat 2196, Int.negSucc 6924, Int.ofNat 7044, Int.negSucc 3753, Int.ofNat 1636,
    Int.negSucc 580, Int.ofNat 174, Int.negSucc 45, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 359594702101665, Int.negSucc 805685652850271, Int.ofNat 1428757845461295, Int.negSucc 2988155702954055, Int.ofNat 4878673014448690, Int.negSucc 5706844269105938, Int.ofNat 4656967370357233, Int.negSucc 2344409963889191,
    Int.ofNat 183893068570355, Int.ofNat 883386228546309, Int.negSucc 924948334987471, Int.ofNat 548373965031704, Int.negSucc 225101729976837, Int.ofNat 71309254481799, Int.negSucc 19280315772223, Int.ofNat 2810033215635,
    Int.ofNat 1590552918612, Int.negSucc 1062612010777, Int.ofNat 739754764, Int.ofNat 358626387802, Int.negSucc 466381817615, Int.ofNat 270364409504, Int.ofNat 160146709171, Int.negSucc 289653494482,
    Int.ofNat 43116429850, Int.ofNat 165376543279, Int.negSucc 91222264072, Int.negSucc 48530099650, Int.ofNat 65639270807, Int.negSucc 31276687042, Int.negSucc 13326831157, Int.ofNat 30103522579,
    Int.negSucc 19805866521, Int.ofNat 13775705401, Int.ofNat 25758985593, Int.negSucc 39663135936, Int.negSucc 19987391580, Int.ofNat 35777752473, Int.ofNat 13056884858, Int.negSucc 20645310415,
    Int.negSucc 7646440311, Int.ofNat 8579629093, Int.ofNat 3887729280, Int.negSucc 2533789332, Int.negSucc 1607249589, Int.ofNat 436147533, Int.ofNat 496475667, Int.ofNat 7201197,
    Int.negSucc 98320262, Int.negSucc 22671332, Int.ofNat 4791936, Int.ofNat 4656584, Int.ofNat 3408206, Int.negSucc 1194519, Int.negSucc 260433, Int.ofNat 336410,
    Int.negSucc 341413, Int.ofNat 110786, Int.ofNat 1140, Int.negSucc 22998, Int.ofNat 20283, Int.negSucc 9737, Int.ofNat 3724, Int.negSucc 1111,
    Int.ofNat 260, Int.negSucc 43, Int.ofNat 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p3 : List (List Int) := [
  [
    Int.negSucc 1508350771501329, Int.ofNat 3628195980911450, Int.negSucc 5023726576400155, Int.ofNat 6101981282974300, Int.negSucc 5759323036904122, Int.ofNat 3730375630095345, Int.negSucc 898664201728607, Int.negSucc 1354659958371568,
    Int.ofNat 2210146734266598, Int.negSucc 1863647972708451, Int.ofNat 1072905483320043, Int.negSucc 440317938533189, Int.ofNat 125495861965806, Int.negSucc 20236913173140, Int.negSucc 2719646180206, Int.ofNat 3468650483658,
    Int.negSucc 504531250019, Int.negSucc 845686608953, Int.ofNat 567070346528, Int.negSucc 219670579801, Int.ofNat 22198762224, Int.ofNat 258845431901, Int.negSucc 284232905951, Int.negSucc 8824265112,
    Int.ofNat 194628814371, Int.negSucc 54736221647, Int.negSucc 101666181549, Int.ofNat 62767521488, Int.ofNat 26464115563, Int.negSucc 62684308963, Int.ofNat 24514777607, Int.ofNat 22736230721,
    Int.negSucc 24289643315, Int.ofNat 26144190962, Int.ofNat 2390354306, Int.negSucc 45994776647, Int.ofNat 8473081789, Int.ofNat 38386449966, Int.negSucc 6693323829, Int.negSucc 22408974392,
    Int.ofNat 2181825503, Int.ofNat 10052461144, Int.ofNat 170022692, Int.negSucc 3507676449, Int.negSucc 544975370, Int.ofNat 904382859, Int.ofNat 272955595, Int.negSucc 142987216,
    Int.negSucc 62305390, Int.negSucc 2520791, Int.ofNat 3395012, Int.ofNat 9319707, Int.negSucc 747924, Int.negSucc 1802562, Int.ofNat 1141447, Int.negSucc 498330,
    Int.negSucc 66756, Int.ofNat 153064, Int.negSucc 88716, Int.ofNat 33473, Int.negSucc 3082, Int.negSucc 4020, Int.ofNat 3500, Int.negSucc 1783,
    Int.ofNat 697, Int.negSucc 225, Int.ofNat 62, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 801533376353347, Int.negSucc 2228203030535076, Int.ofNat 3251967053147515, Int.negSucc 3070613160225787, Int.ofNat 1104241603995850, Int.ofNat 1561432821026742, Int.negSucc 3256445169094229, Int.ofNat 3230997338415781,
    Int.negSucc 2052376080468952, Int.ofNat 787107912813227, Int.negSucc 62523069666178, Int.negSucc 140863152523887, Int.ofNat 112617758974664, Int.negSucc 55153634027464, Int.ofNat 21487601057968, Int.negSucc 5323243557813,
    Int.negSucc 665228607080, Int.ofNat 785156335199, Int.ofNat 283798672092, Int.negSucc 478816281216, Int.ofNat 265673111564, Int.negSucc 48489183005, Int.negSucc 152137804279, Int.ofNat 190720958397,
    Int.negSucc 3358183629, Int.negSucc 107578545058, Int.ofNat 14128949328, Int.ofNat 63438572683, Int.negSucc 37339255937, Int.negSucc 36615656237, Int.ofNat 51268929730, Int.negSucc 1638998822,
    Int.negSucc 14653364059, Int.ofNat 26942496839, Int.negSucc 26850740056, Int.negSucc 30434293839, Int.ofNat 37351319815, Int.ofNat 22538094100, Int.negSucc 26012966172, Int.negSucc 13206204439,
    Int.ofNat 12198623056, Int.ofNat 6369106535, Int.negSucc 4016728299, Int.negSucc 2429510800, Int.ofNat 827054606, Int.ofNat 640431401, Int.negSucc 15262658, Int.negSucc 72941368,
    Int.negSucc 75364759, Int.negSucc 8170699, Int.ofNat 38646463, Int.negSucc 5733000, Int.negSucc 7358400, Int.ofNat 6107534, Int.negSucc 2012160, Int.negSucc 587289,
    Int.ofNat 885874, Int.negSucc 473004, Int.ofNat 132128, Int.ofNat 14324, Int.negSucc 36916, Int.ofNat 24326, Int.negSucc 11106, Int.ofNat 4045,
    Int.negSucc 1235, Int.ofNat 322, Int.negSucc 73, Int.ofNat 14, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 375980354244246, Int.negSucc 672274580473556, Int.ofNat 887791889573255, Int.negSucc 2004780996297959, Int.ofNat 3608704444538395, Int.negSucc 4398057999169584, Int.ofNat 3543254970697576, Int.negSucc 1566621889870264,
    Int.negSucc 247826037795223, Int.ofNat 1065052488640904, Int.negSucc 982263616670510, Int.ofNat 566493231314456, Int.negSucc 234184261163063, Int.ofNat 74791951444552, Int.negSucc 19217180297779, Int.ofNat 3006164930510,
    Int.ofNat 169478652781, Int.ofNat 247230744523, Int.negSucc 392869409701, Int.ofNat 9946731500, Int.ofNat 253794926508, Int.negSucc 259946982481, Int.ofNat 103389563796, Int.ofNat 121005947609,
    Int.negSucc 157915305390, Int.negSucc 9116557666, Int.ofNat 80540721675, Int.negSucc 3509826248, Int.negSucc 72243998760, Int.ofNat 26910589262, Int.ofNat 59327595056, Int.negSucc 39854401762,
    Int.negSucc 6674320606, Int.ofNat 23068148898, Int.negSucc 35267518885, Int.negSucc 3862499590, Int.ofNat 41528819470, Int.negSucc 2237036748, Int.negSucc 27763516449, Int.ofNat 790718529,
    Int.ofNat 13121949173, Int.ofNat 937361682, Int.negSucc 4509241779, Int.negSucc 1151357141, Int.ofNat 1021511772, Int.ofNat 700670186, Int.negSucc 106894326, Int.negSucc 304203741,
    Int.ofNat 18676972, Int.ofNat 92764663, Int.negSucc 33337061, Int.negSucc 7749847, Int.ofNat 15670195, Int.negSucc 7663974, Int.negSucc 5118, Int.ofNat 2014743,
    Int.negSucc 1375469, Int.ofNat 463655, Int.negSucc 7697, Int.negSucc 88279, Int.ofNat 63821, Int.negSucc 29273, Int.ofNat 10239, Int.negSucc 2861,
    Int.ofNat 637, Int.negSucc 106, Int.ofNat 9, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 700597892138341, Int.ofNat 1926891026812396, Int.negSucc 3175023637666064, Int.ofNat 4270957464882315, Int.negSucc 4246122240260838, Int.ofNat 2761042579484364, Int.negSucc 482699890559183, Int.negSucc 1398962023332046,
    Int.ofNat 2114314823456980, Int.negSucc 1780542291299341, Int.ofNat 1043880594288315, Int.negSucc 443070589309529, Int.ofNat 133053630195617, Int.negSucc 24033332153506, Int.negSucc 763268732843, Int.ofNat 1981383314400,
    Int.negSucc 32152679879, Int.negSucc 262214851426, Int.negSucc 307645420011, Int.ofNat 385646938475, Int.negSucc 21667531605, Int.negSucc 230272343697, Int.ofNat 262489753747, Int.negSucc 108250930562,
    Int.negSucc 113283516234, Int.ofNat 142101956064, Int.negSucc 3606701682, Int.negSucc 84656615151, Int.ofNat 7967858165, Int.ofNat 81093275492, Int.negSucc 18988642785, Int.negSucc 55835188654,
    Int.ofNat 44472015425, Int.ofNat 3525300668, Int.negSucc 51952874907, Int.ofNat 26880315956, Int.ofNat 40939832541, Int.negSucc 26151685265, Int.negSucc 25282112032, Int.ofNat 14074163267,
    Int.ofNat 13064878161, Int.negSucc 4907540254, Int.negSucc 5743026212, Int.ofNat 1037856683, Int.ofNat 2142845978, Int.negSucc 125042385, Int.negSucc 670235139, Int.ofNat 77996276,
    Int.ofNat 150768474, Int.negSucc 74711327, Int.ofNat 122067, Int.ofNat 26348479, Int.negSucc 16012259, Int.ofNat 1308795, Int.ofNat 3488545, Int.negSucc 2583159,
    Int.ofNat 818083, Int.ofNat 49868, Int.negSucc 194398, Int.ofNat 118177, Int.negSucc 43281, Int.ofNat 9426, Int.ofNat 33, Int.negSucc 1123,
    Int.ofNat 622, Int.negSucc 229, Int.ofNat 66, Int.negSucc 16, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 202663233925766, Int.negSucc 1065870184894808, Int.ofNat 2296994900141588, Int.negSucc 2629867641069192, Int.ofNat 1378022655992393, Int.ofNat 721800013691473, Int.negSucc 2290646703582233, Int.ofNat 2555434713400756,
    Int.negSucc 1804071252520724, Int.ofNat 834657979346965, Int.negSucc 198772649417100, Int.negSucc 40399775955489, Int.ofNat 68098266551276, Int.negSucc 41681278115268, Int.ofNat 18136323683047, Int.negSucc 4718129120924,
    Int.negSucc 268658700626, Int.ofNat 437827052729, Int.ofNat 112808461268, Int.ofNat 100303315599, Int.negSucc 360792279694, Int.ofNat 207117361882, Int.ofNat 133768470029, Int.negSucc 323828918498,
    Int.ofNat 186602814859, Int.ofNat 78031872418, Int.negSucc 181134594329, Int.ofNat 41209319078, Int.ofNat 94900985247, Int.negSucc 24352893235, Int.negSucc 62938410841, Int.ofNat 33955614927,
    Int.ofNat 39721373544, Int.negSucc 67627874953, Int.negSucc 13251858652, Int.ofNat 74655514524, Int.negSucc 531719760, Int.negSucc 54368658244, Int.ofNat 2087442063, Int.ofNat 29421676684,
    Int.negSucc 367587743, Int.negSucc 12561602394, Int.negSucc 297550632, Int.ofNat 4356973568, Int.ofNat 55506440, Int.negSucc 1223255434, Int.ofNat 178260304, Int.ofNat 229914716,
    Int.negSucc 157654981, Int.ofNat 19210328, Int.ofNat 51604459, Int.negSucc 34711617, Int.ofNat 2047510, Int.ofNat 8713758, Int.negSucc 5684247, Int.ofNat 1179042,
    Int.ofNat 623452, Int.negSucc 641512, Int.ofNat 281501, Int.negSucc 56296, Int.negSucc 15178, Int.ofNat 19871, Int.negSucc 10815, Int.ofNat 4257,
    Int.negSucc 1351, Int.ofNat 360, Int.negSucc 82, Int.ofNat 16, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 286357192489494, Int.negSucc 306054838482667, Int.ofNat 102048249991, Int.negSucc 447143644207291, Int.ofNat 1599282042472457, Int.negSucc 2492157956258237, Int.ofNat 2299939761725495, Int.negSucc 1178771513592001,
    Int.negSucc 19351947580580, Int.ofNat 633832466714287, Int.negSucc 640634399556007, Int.ofNat 390619058651524, Int.negSucc 172036956990422, Int.ofNat 60043146657067, Int.negSucc 16982234411663, Int.ofNat 2664940191610,
    Int.ofNat 613502489505, Int.negSucc 284146860825, Int.negSucc 85664734021, Int.ofNat 69341697324, Int.negSucc 147530970630, Int.ofNat 304177678565, Int.negSucc 291010668932, Int.ofNat 8964994881,
    Int.ofNat 267143506910, Int.negSucc 280454523149, Int.ofNat 23808179494, Int.ofNat 187911947195, Int.negSucc 99590978076, Int.negSucc 50278746482, Int.ofNat 58884300916, Int.ofNat 16382843133,
    Int.negSucc 57589507885, Int.negSucc 24327703288, Int.ofNat 72962863058, Int.ofNat 24658418289, Int.negSucc 63974566151, Int.negSucc 16339808022, Int.ofNat 38986802014, Int.ofNat 7908634619,
    Int.negSucc 17554326919, Int.negSucc 2577218642, Int.ofNat 6001681814, Int.ofNat 144861026, Int.negSucc 1477284344, Int.ofNat 467250234, Int.ofNat 123935930, Int.negSucc 315334310,
    Int.ofNat 133789704, Int.ofNat 78608202, Int.negSucc 86521779, Int.ofNat 15501192, Int.ofNat 18001211, Int.negSucc 14326681, Int.ofNat 3409354, Int.ofNat 1503637,
    Int.negSucc 1704988, Int.ofNat 757392, Int.negSucc 138985, Int.negSucc 55248, Int.ofNat 62023, Int.negSucc 32380, Int.ofNat 12223, Int.negSucc 3657,
    Int.ofNat 891, Int.negSucc 176, Int.ofNat 26, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 271643855618091, Int.ofNat 786687073723443, Int.negSucc 1419504473374112, Int.ofNat 2090746792820129, Int.negSucc 2253226248388400, Int.ofNat 1564335912707909, Int.negSucc 279063999686656, Int.negSucc 896237934908126,
    Int.ofNat 1400394069568743, Int.negSucc 1221451969341599, Int.ofNat 743931248959779, Int.negSucc 331920442755169, Int.ofNat 108736432545402, Int.negSucc 24761603616648, Int.ofNat 2539815117456, Int.ofNat 620401539720,
    Int.ofNat 149240013092, Int.negSucc 537072995539, Int.ofNat 317559435107, Int.negSucc 171077917264, Int.ofNat 114922298297, Int.ofNat 35622504723, Int.negSucc 282747083004, Int.ofNat 358480565347,
    Int.negSucc 161362445054, Int.negSucc 161655229668, Int.ofNat 323058238986, Int.negSucc 127322984050, Int.negSucc 122914971514, Int.ofNat 150725806736, Int.negSucc 25222680368, Int.negSucc 78797784042,
    Int.ofNat 23837891363, Int.ofNat 46370419918, Int.ofNat 13054659090, Int.negSucc 37268237455, Int.negSucc 23261204104, Int.ofNat 24913523994, Int.ofNat 14640976166, Int.negSucc 11476778002,
    Int.negSucc 5002982129, Int.ofNat 3245124197, Int.ofNat 306807834, Int.negSucc 97656177, Int.ofNat 715004087, Int.negSucc 556257009, Int.negSucc 401627899, Int.ofNat 419165261,
    Int.ofNat 45568657, Int.negSucc 168478605, Int.ofNat 54861240, Int.ofNat 24710889, Int.negSucc 27755180, Int.ofNat 8285025, Int.ofNat 2098606, Int.negSucc 3116845,
    Int.ofNat 1440150, Int.negSucc 253437, Int.negSucc 116453, Int.ofNat 118532, Int.negSucc 55925, Int.ofNat 17616, Int.negSucc 3563, Int.ofNat 159,
    Int.ofNat 228, Int.negSucc 122, Int.ofNat 41, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 39076373157042, Int.negSucc 350616385717843, Int.ofNat 1184176707060893, Int.negSucc 1516201685083345, Int.ofNat 873150391016527, Int.ofNat 363929287938013, Int.negSucc 1369981083119397, Int.ofNat 1619972420662776,
    Int.negSucc 1219277873906297, Int.ofNat 627257297167963, Int.negSucc 201649237048025, Int.ofNat 15467132499492, Int.ofNat 26540785811100, Int.negSucc 21064013788078, Int.ofNat 9902068569010, Int.negSucc 2425941406681,
    Int.negSucc 445796575578, Int.ofNat 339753362590, Int.ofNat 260000532799, Int.negSucc 376534202164, Int.ofNat 266089584340, Int.negSucc 220778731494, Int.ofNat 111869586416, Int.ofNat 133014656265,
    Int.negSucc 334609157364, Int.ofNat 304781200819, Int.ofNat 11142604521, Int.negSucc 279259134630, Int.ofNat 226773999752, Int.ofNat 14811194117, Int.negSucc 175307984363, Int.ofNat 91893111675,
    Int.ofNat 54599637311, Int.negSucc 52535119019, Int.ofNat 5047575745, Int.ofNat 4726084974, Int.negSucc 16325858482, Int.ofNat 8193916183, Int.ofNat 12867401581, Int.negSucc 4197473614,
    Int.negSucc 8073609264, Int.ofNat 67116279, Int.ofNat 4509515740, Int.ofNat 833940481, Int.negSucc 2268784829, Int.negSucc 339491924, Int.ofNat 979472571, Int.negSucc 71094374,
    Int.negSucc 305041083, Int.ofNat 126222958, Int.ofNat 37214149, Int.negSucc 50412764, Int.ofNat 14392425, Int.ofNat 4724269, Int.negSucc 5779232, Int.ofNat 2203126,
    Int.negSucc 61330, Int.negSucc 399551, Int.ofNat 248997, Int.negSucc 78841, Int.ofNat 6158, Int.ofNat 8691, Int.negSucc 6315, Int.ofNat 2750,
    Int.negSucc 918, Int.ofNat 252, Int.negSucc 59, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p4 : List (List Int) := [
  [
    Int.ofNat 210737010245826, Int.negSucc 204818243137408, Int.negSucc 113087442906402, Int.negSucc 26669348086185, Int.ofNat 671972785475051, Int.negSucc 1264601026747172, Int.ofNat 1266283508686001, Int.negSucc 703005302354082,
    Int.ofNat 42137603406248, Int.ofNat 320711913773881, Int.negSucc 345272332221913, Int.ofNat 217106575143707, Int.negSucc 98676444756919, Int.ofNat 36070426974224, Int.negSucc 10976029378189, Int.ofNat 2154942743919,
    Int.negSucc 61381222431, Int.ofNat 246929338075, Int.negSucc 404767789618, Int.ofNat 140726641144, Int.ofNat 128576656343, Int.negSucc 257334627469, Int.ofNat 296357491058, Int.negSucc 227141763428,
    Int.ofNat 36991131324, Int.ofNat 234977325949, Int.negSucc 339976292059, Int.ofNat 145522746403, Int.ofNat 157057460336, Int.negSucc 277942939198, Int.ofNat 91374593212, Int.ofNat 133321152522,
    Int.negSucc 137320800323, Int.ofNat 18903799722, Int.ofNat 75385777201, Int.negSucc 69935000219, Int.negSucc 24700357904, Int.ofNat 57681583098, Int.ofNat 6286463197, Int.negSucc 32726979636,
    Int.negSucc 2203329875, Int.ofNat 15154391060, Int.ofNat 833888351, Int.negSucc 6130458694, Int.ofNat 103208972, Int.ofNat 2150725346, Int.negSucc 425900245, Int.negSucc 563102270,
    Int.ofNat 297136131, Int.ofNat 52661830, Int.negSucc 100871458, Int.ofNat 30594751, Int.ofNat 10170145, Int.negSucc 12392281, Int.ofNat 4326618, Int.ofNat 332717,
    Int.negSucc 1119116, Int.ofNat 601619, Int.negSucc 150430, Int.negSucc 17263, Int.ofNat 37396, Int.negSucc 21499, Int.ofNat 8463, Int.negSucc 2603,
    Int.ofNat 652, Int.negSucc 134, Int.ofNat 22, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 108401759411326, Int.ofNat 326043760032735, Int.negSucc 621145400520647, Int.ofNat 951633092114174, Int.negSucc 1042698147664298, Int.ofNat 699923428046685, Int.negSucc 40708661402739, Int.negSucc 564045438587758,
    Int.ofNat 811175621816802, Int.negSucc 693095395197331, Int.ofNat 419230280274796, Int.negSucc 187445073944139, Int.ofNat 62695096580349, Int.negSucc 15469116597051, Int.ofNat 2324719197555, Int.ofNat 85040293867,
    Int.negSucc 21084901330, Int.negSucc 45887331311, Int.negSucc 199262817566, Int.ofNat 333412831194, Int.negSucc 261384444481, Int.ofNat 98804162307, Int.ofNat 88822497796, Int.negSucc 224344287321,
    Int.ofNat 296142823485, Int.negSucc 182276836231, Int.negSucc 81993005435, Int.ofNat 284411491660, Int.negSucc 262644894301, Int.negSucc 23826252678, Int.ofNat 246507109634, Int.negSucc 163569618363,
    Int.negSucc 34853755414, Int.ofNat 157411964767, Int.negSucc 99119509167, Int.negSucc 83213939547, Int.ofNat 110034078881, Int.ofNat 30434240197, Int.negSucc 70169967317, Int.negSucc 7798930230,
    Int.ofNat 33459815798, Int.ofNat 390463403, Int.negSucc 12980278421, Int.ofNat 1406947408, Int.ofNat 4108618833, Int.negSucc 1253184417, Int.negSucc 913578543, Int.ofNat 626040171,
    Int.ofNat 37571602, Int.negSucc 178585199, Int.ofNat 65020662, Int.ofNat 13745316, Int.negSucc 22019511, Int.ofNat 8244558, Int.ofNat 441923, Int.negSucc 2012708,
    Int.ofNat 1071762, Int.negSucc 241442, Int.negSucc 51473, Int.ofNat 72733, Int.negSucc 36483, Int.ofNat 11916, Int.negSucc 2560, Int.ofNat 201,
    Int.ofNat 114, Int.negSucc 69, Int.ofNat 23, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 71120876723804, Int.negSucc 98003896953180, Int.ofNat 562363309645450, Int.negSucc 741481540758648, Int.ofNat 378496313426114, Int.ofNat 299987667618265, Int.negSucc 829043512361132, Int.ofNat 927923918712458,
    Int.negSucc 673724211575216, Int.ofNat 331608446004366, Int.negSucc 96742282497215, Int.ofNat 54771980245, Int.ofNat 18014835580516, Int.negSucc 12708672870212, Int.ofNat 5970608645684, Int.negSucc 1801661402407,
    Int.ofNat 126635463089, Int.negSucc 30542318114, Int.ofNat 174609292921, Int.negSucc 22417457126, Int.negSucc 186793524841, Int.ofNat 291519032477, Int.negSucc 211329214537, Int.ofNat 83381046291,
    Int.ofNat 86051057244, Int.negSucc 251261000546, Int.ofNat 242485515291, Int.negSucc 91089626919, Int.negSucc 173324039633, Int.ofNat 293926315816, Int.negSucc 89174549287, Int.negSucc 141023823364,
    Int.ofNat 200320244345, Int.negSucc 70903377003, Int.negSucc 151448164240, Int.ofNat 144341097867, Int.ofNat 70058676569, Int.negSucc 111809911001, Int.negSucc 19978021203, Int.ofNat 58579819245,
    Int.ofNat 671712444, Int.negSucc 23363947624, Int.ofNat 3453041107, Int.ofNat 7160772262, Int.negSucc 2617104460, Int.negSucc 1446162890, Int.ofNat 1150016632, Int.ofNat 15129753,
    Int.negSucc 299656863, Int.ofNat 112368270, Int.ofNat 23567465, Int.negSucc 36204519, Int.ofNat 11808181, Int.ofNat 2052010, Int.negSucc 3526767, Int.ofNat 1430792,
    Int.negSucc 73914, Int.negSucc 232666, Int.ofNat 145698, Int.negSucc 43621, Int.ofNat 1340, Int.ofNat 6229, Int.negSucc 4102, Int.ofNat 1718,
    Int.negSucc 559, Int.ofNat 150, Int.negSucc 34, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 118036107939576, Int.negSucc 114321694320710, Int.negSucc 66219707431367, Int.negSucc 4136575205601, Int.ofNat 349317151291606, Int.negSucc 659725802561519, Int.ofNat 643864911454829, Int.negSucc 326249044206287,
    Int.negSucc 30544258875819, Int.ofNat 213334616430020, Int.negSucc 209552974704973, Int.ofNat 127436399692012, Int.negSucc 56844511797295, Int.ofNat 20527547629875, Int.negSucc 6202899468507, Int.ofNat 1130932157674,
    Int.ofNat 203899034413, Int.negSucc 182830781407, Int.ofNat 128704463012, Int.negSucc 153695525086, Int.ofNat 151832287621, Int.ofNat 310983061, Int.negSucc 163094927409, Int.ofNat 213426532192,
    Int.negSucc 205484713792, Int.ofNat 43749009129, Int.ofNat 122831091871, Int.negSucc 226022422769, Int.ofNat 204817976715, Int.ofNat 50799347524, Int.negSucc 226464683773, Int.ofNat 162292889876,
    Int.ofNat 11894367180, Int.negSucc 195242603912, Int.ofNat 137721915033, Int.ofNat 116142430548, Int.negSucc 143641570057, Int.negSucc 39609133736, Int.ofNat 86986500788, Int.ofNat 2792821000,
    Int.negSucc 37419170679, Int.ofNat 6204025499, Int.ofNat 11712590994, Int.negSucc 4781418068, Int.negSucc 2276032172, Int.ofNat 2038091055, Int.negSucc 31176052, Int.negSucc 520671563,
    Int.ofNat 201044696, Int.ofNat 46051980, Int.negSucc 66723521, Int.ofNat 18874339, Int.ofNat 6461777, Int.negSucc 7385174, Int.ofNat 2331754, Int.ofNat 368998,
    Int.negSucc 708931, Int.ofNat 340782, Int.negSucc 66939, Int.negSucc 22361, Int.ofNat 26415, Int.negSucc 13699, Int.ofNat 5087, Int.negSucc 1493,
    Int.ofNat 356, Int.negSucc 69, Int.ofNat 10, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 29970945267210, Int.ofNat 125600547391523, Int.negSucc 292852695691943, Int.ofNat 459573783406504, Int.negSucc 476077399555864, Int.ofNat 261057575211016, Int.ofNat 96144411032163, Int.negSucc 392123685530604,
    Int.ofNat 482705876645798, Int.negSucc 386013191132189, Int.ofNat 223216341651293, Int.negSucc 95873915489273, Int.ofNat 30652176034135, Int.negSucc 6980081109794, Int.ofNat 706169282579, Int.ofNat 355209973970,
    Int.negSucc 147900586583, Int.negSucc 4825444359, Int.ofNat 38460457997, Int.negSucc 77609379841, Int.ofNat 141392142221, Int.negSucc 198225370940, Int.ofNat 102684405294, Int.negSucc 2542998391,
    Int.negSucc 130671299829, Int.ofNat 204513866296, Int.negSucc 130856814902, Int.ofNat 27799192718, Int.ofNat 156558522530, Int.negSucc 222591816650, Int.ofNat 54986498495, Int.ofNat 108346610105,
    Int.negSucc 185758786827, Int.ofNat 82652732247, Int.ofNat 151984608615, Int.negSucc 148618537661, Int.negSucc 64618993100, Int.ofNat 110139064243, Int.ofNat 8350988161, Int.negSucc 52975916543,
    Int.ofNat 8823738170, Int.ofNat 17503109330, Int.negSucc 7614040424, Int.negSucc 3367075754, Int.ofNat 3298965950, Int.negSucc 137474905, Int.negSucc 833704042, Int.ofNat 344226416,
    Int.ofNat 70217014, Int.negSucc 111431783, Int.ofNat 31720185, Int.ofNat 11398637, Int.negSucc 12627781, Int.ofNat 3715371, Int.ofNat 857124, Int.negSucc 1273726,
    Int.ofNat 548387, Int.negSucc 70358, Int.negSucc 60073, Int.ofNat 49176, Int.negSucc 20876, Int.ofNat 5823, Int.negSucc 899, Int.negSucc 94,
    Int.ofNat 125, Int.negSucc 53, Int.ofNat 16, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 57072061665688, Int.negSucc 18906530741608, Int.ofNat 267964769495761, Int.negSucc 342487086608629, Int.ofNat 114047491943820, Int.ofNat 263429091141658, Int.negSucc 520741465723948, Int.ofNat 522137413873148,
    Int.negSucc 341734967257998, Int.ofNat 141518414992791, Int.negSucc 21645446276143, Int.negSucc 16698291698839, Int.ofNat 16317258216956, Int.negSucc 8701608006975, Int.ofNat 3550601953970, Int.negSucc 881791633025,
    Int.negSucc 134656592760, Int.ofNat 201625788435, Int.negSucc 97861562643, Int.ofNat 32927267167, Int.negSucc 40971958620, Int.negSucc 53111136821, Int.ofNat 136370413165, Int.negSucc 144269641291,
    Int.ofNat 115389326013, Int.ofNat 27655621913, Int.negSucc 114026646554, Int.ofNat 152499452202, Int.negSucc 121610082197, Int.negSucc 59663003946, Int.ofNat 158661938935, Int.negSucc 120052621826,
    Int.ofNat 1908573175, Int.ofNat 159914805003, Int.negSucc 120369162119, Int.negSucc 89041140345, Int.ofNat 119770314526, Int.ofNat 18567200345, Int.negSucc 67206557246, Int.ofNat 9720202495,
    Int.ofNat 24410219505, Int.negSucc 10597443381, Int.negSucc 4993321892, Int.ofNat 4913291028, Int.negSucc 177569339, Int.negSucc 1296010162, Int.ofNat 516795677, Int.ofNat 129397171,
    Int.negSucc 175179051, Int.ofNat 40188919, Int.ofNat 23593452, Int.negSucc 19326538, Int.ofNat 3412984, Int.ofNat 2720712, Int.negSucc 2132557, Int.ofNat 537250,
    Int.ofNat 154895, Int.negSucc 199632, Int.ofNat 88895, Int.negSucc 17436, Int.negSucc 4639, Int.ofNat 5811, Int.negSucc 3031, Int.ofNat 1142,
    Int.negSucc 346, Int.ofNat 88, Int.negSucc 19, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 55381895999384, Int.negSucc 53707110816524, Int.negSucc 22319178404102, Int.negSucc 35950518490213, Int.ofNat 224246239775861, Int.negSucc 368072951088618, Int.ofNat 322075982268587, Int.negSucc 121930061429661,
    Int.negSucc 76231774662421, Int.ofNat 160917344553315, Int.negSucc 138892323294469, Int.ofNat 79454733722668, Int.negSucc 33682935840293, Int.ofNat 11453362217908, Int.negSucc 3237827732016, Int.ofNat 526829991211,
    Int.ofNat 71419235192, Int.negSucc 23657437039, Int.negSucc 99552096513, Int.ofNat 104201024047, Int.negSucc 87365010406, Int.ofNat 96013752356, Int.negSucc 26566230677, Int.negSucc 24793349869,
    Int.ofNat 110016761857, Int.negSucc 132275391259, Int.ofNat 58848750819, Int.ofNat 6600858146, Int.negSucc 115960928142, Int.ofNat 135129157894, Int.negSucc 26821482504, Int.negSucc 67070090174,
    Int.ofNat 130597855814, Int.negSucc 65959350250, Int.negSucc 102644092094, Int.ofNat 109679776997, Int.ofNat 31520465767, Int.negSucc 75787068606, Int.ofNat 7974481612, Int.ofNat 31351957821,
    Int.negSucc 13222867442, Int.negSucc 7107261385, Int.ofNat 6867863233, Int.negSucc 153596758, Int.negSucc 1969364655, Int.ofNat 761389667, Int.ofNat 238632644, Int.negSucc 286058750,
    Int.ofNat 52150581, Int.ofNat 49438524, Int.negSucc 33503156, Int.ofNat 2699659, Int.ofNat 6976260, Int.negSucc 4202724, Int.ofNat 593928, Int.ofNat 643022,
    Int.negSucc 517736, Int.ofNat 183704, Int.negSucc 13048, Int.negSucc 25927, Int.ofNat 19286, Int.negSucc 8610, Int.ofNat 2891, Int.negSucc 773,
    Int.ofNat 165, Int.negSucc 27, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1922285112994, Int.ofNat 43237134217697, Int.negSucc 153811755494657, Int.ofNat 246010488885551, Int.negSucc 230642421995279, Int.ofNat 83006204873254, Int.ofNat 122793564243495, Int.negSucc 269054768408628,
    Int.ofNat 291066335570713, Int.negSucc 216333874410553, Int.ofNat 117859774412270, Int.negSucc 47565292850645, Int.ofNat 13948401781190, Int.negSucc 2727552148987, Int.ofNat 110947413537, Int.ofNat 120004763409,
    Int.ofNat 49049210284, Int.negSucc 107514012060, Int.ofNat 71149393605, Int.ofNat 2835031767, Int.negSucc 13578195757, Int.ofNat 62804991318, Int.negSucc 84313401721, Int.ofNat 76518105712,
    Int.negSucc 52104501137, Int.negSucc 39705196647, Int.ofNat 79407104106, Int.negSucc 91434580946, Int.ofNat 59727386013, Int.ofNat 46994020525, Int.negSucc 92643579088, Int.ofNat 74220542020,
    Int.negSucc 6335867076, Int.negSucc 98510781646, Int.ofNat 80862922352, Int.ofNat 44020295888, Int.negSucc 75044615279, Int.ofNat 2637110816, Int.ofNat 36741863188, Int.negSucc 14279777019,
    Int.negSucc 9588089366, Int.ofNat 8698358611, Int.ofNat 62798862, Int.negSucc 2762624340, Int.ofNat 1013576650, Int.ofNat 391589425, Int.negSucc 423045006, Int.ofNat 62825662,
    Int.ofNat 83323909, Int.negSucc 50708342, Int.ofNat 1195071, Int.ofNat 12246906, Int.negSucc 6429878, Int.ofNat 426923, Int.ofNat 1277376, Int.negSucc 838131,
    Int.ofNat 229600, Int.ofNat 26692, Int.negSucc 58761, Int.ofNat 31792, Int.negSucc 10509, Int.ofNat 1989, Int.ofNat 96, Int.negSucc 258,
    Int.ofNat 126, Int.negSucc 43, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc2_p5 : List (List Int) := [
  [
    Int.negSucc 36558299153518, Int.negSucc 406135020480, Int.ofNat 132529413538264, Int.negSucc 157159813651647, Int.ofNat 12538300873144, Int.ofNat 197454463658523, Int.negSucc 316978277040946, Int.ofNat 284503019684993,
    Int.negSucc 161676918748983, Int.ofNat 46895741841432, Int.ofNat 10474700272058, Int.negSucc 20659123930815, Int.ofNat 13251072768323, Int.negSucc 5948873884707, Int.ofNat 2182526881198, Int.negSucc 535743205305,
    Int.ofNat 4816152994, Int.ofNat 26881599378, Int.ofNat 71828078901, Int.negSucc 77817892505, Int.ofNat 50670121331, Int.negSucc 36276863984, Int.negSucc 5813710189, Int.ofNat 26264002927,
    Int.negSucc 69746976819, Int.ofNat 71060735842, Int.negSucc 24720411817, Int.negSucc 14399997697, Int.ofNat 71747279699, Int.negSucc 71002759570, Int.ofNat 13245496381, Int.ofNat 35369108842,
    Int.negSucc 75020442019, Int.ofNat 42290977622, Int.ofNat 50563216532, Int.negSucc 64092517269, Int.negSucc 5041488356, Int.ofNat 39120280079, Int.negSucc 13227020061, Int.negSucc 12250709726,
    Int.ofNat 10104360415, Int.ofNat 646503230, Int.negSucc 3702386880, Int.ofNat 1197290886, Int.ofNat 661507856, Int.negSucc 593080364, Int.ofNat 41578977, Int.ofNat 144544274,
    Int.negSucc 68662411, Int.negSucc 9657697, Int.ofNat 22422548, Int.negSucc 8136428, Int.negSucc 1613302, Int.ofNat 2873242, Int.negSucc 1213573, Int.ofNat 44413,
    Int.ofNat 236903, Int.negSucc 152813, Int.ofNat 48344, Int.negSucc 2262, Int.negSucc 6976, Int.ofNat 4915, Int.negSucc 2170, Int.ofNat 742,
    Int.negSucc 209, Int.ofNat 50, Int.negSucc 10, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 20949531828089, Int.negSucc 19925475959375, Int.negSucc 953341783940, Int.negSucc 46968167910527, Int.ofNat 147452596848038, Int.negSucc 204586332559356, Int.ofNat 152262212251041, Int.negSucc 26229827224093,
    Int.negSucc 81719061538033, Int.ofNat 116165413049203, Int.negSucc 90620703157091, Int.ofNat 49008517054821, Int.negSucc 19778972794575, Int.ofNat 6389003385897, Int.negSucc 1735164500838, Int.ofNat 346707364017,
    Int.negSucc 22453324001, Int.ofNat 23019557378, Int.negSucc 40062249926, Int.negSucc 1766452494, Int.ofNat 22638777615, Int.negSucc 48604316045, Int.ofNat 45019784354, Int.negSucc 34550366108,
    Int.ofNat 18354576000, Int.ofNat 27879082489, Int.negSucc 45294588417, Int.ofNat 49847779566, Int.negSucc 26512935092, Int.negSucc 27385678133, Int.ofNat 47539272074, Int.negSucc 40646999271,
    Int.ofNat 6347321156, Int.ofNat 47927999107, Int.negSucc 44901424059, Int.negSucc 12853438130, Int.ofNat 36941039706, Int.negSucc 9855966362, Int.negSucc 14272982710, Int.ofNat 10549496565,
    Int.ofNat 1486981711, Int.negSucc 4584310515, Int.ofNat 1296134320, Int.ofNat 1007077841, Int.negSucc 797316501, Int.ofNat 2677667, Int.ofNat 235440786, Int.negSucc 96302060,
    Int.negSucc 27110640, Int.ofNat 39885891, Int.negSucc 11629500, Int.negSucc 5005602, Int.ofNat 5802102, Int.negSucc 1996786, Int.negSucc 249367, Int.ofNat 615840,
    Int.negSucc 327162, Int.ofNat 79335, Int.ofNat 12644, Int.negSucc 22686, Int.ofNat 12819, Int.negSucc 4971, Int.ofNat 1482, Int.negSucc 345,
    Int.ofNat 59, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10821560796826, Int.ofNat 12099204375453, Int.negSucc 86419347873024, Int.ofNat 138390769642008, Int.negSucc 114356736069533, Int.ofNat 14449833316978, Int.ofNat 104249531398676, Int.negSucc 174032472617990,
    Int.ofNat 169535749458550, Int.negSucc 116814716720458, Int.ofNat 59171658630102, Int.negSucc 21782381216592, Int.ofNat 5437331193133, Int.negSucc 601155538616, Int.negSucc 234764753278, Int.ofNat 152190963894,
    Int.negSucc 26562910552, Int.negSucc 4200147756, Int.negSucc 33906664144, Int.ofNat 39738488854, Int.negSucc 27808496644, Int.ofNat 12753048055, Int.ofNat 10749293624, Int.negSucc 19378342596,
    Int.ofNat 37308587586, Int.negSucc 33303127551, Int.ofNat 11118742693, Int.ofNat 10408555182, Int.negSucc 37604905079, Int.ofNat 34212478806, Int.negSucc 8066138417, Int.negSucc 15873100807,
    Int.ofNat 36267131355, Int.negSucc 23273451158, Int.negSucc 17935549862, Int.ofNat 30456898717, Int.negSucc 4865174718, Int.negSucc 15156076292, Int.ofNat 9669545949, Int.ofNat 2615582032,
    Int.negSucc 5174266326, Int.ofNat 1136774870, Int.ofNat 1411186854, Int.negSucc 948975058, Int.negSucc 89703084, Int.ofNat 338676207, Int.negSucc 111474441, Int.negSucc 55530374,
    Int.ofNat 58718619, Int.negSucc 12144130, Int.negSucc 10404990, Int.ofNat 8846041, Int.negSucc 2193690, Int.negSucc 938744, Int.ofNat 1067651, Int.negSucc 431396,
    Int.ofNat 39494, Int.ofNat 60029, Int.negSucc 44315, Int.ofNat 17354, Int.negSucc 3876, Int.negSucc 54, Int.ofNat 510, Int.negSucc 284,
    Int.ofNat 106, Int.negSucc 31, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 19845338858253, Int.ofNat 713004803136, Int.ofNat 66082479152982, Int.negSucc 69225499091355, Int.negSucc 18336061504684, Int.ofNat 130365082168163, Int.negSucc 180214911314559, Int.ofNat 143784384978679,
    Int.negSucc 66046615116367, Int.ofNat 4130486836569, Int.ofNat 19926581109898, Int.negSucc 18165619587155, Int.ofNat 9729270973530, Int.negSucc 3946719895583, Int.ofNat 1349706165567, Int.negSucc 347041781389,
    Int.ofNat 19710325071, Int.ofNat 8890811284, Int.ofNat 16026251117, Int.negSucc 1844636090, Int.negSucc 15207491544, Int.ofNat 29061425123, Int.negSucc 22483310686, Int.ofNat 14891527693,
    Int.negSucc 5026561907, Int.negSucc 14331151181, Int.ofNat 22239006608, Int.negSucc 24906555759, Int.ofNat 11929850971, Int.ofNat 11959719880, Int.negSucc 21719392489, Int.ofNat 19998421812,
    Int.negSucc 4977734834, Int.negSucc 18378876362, Int.ofNat 20880256556, Int.ofNat 177507474, Int.negSucc 14219081502, Int.ofNat 7618739628, Int.ofNat 3645964785, Int.negSucc 5321974064,
    Int.ofNat 762843045, Int.ofNat 1839019803, Int.negSucc 1047375012, Int.negSucc 250803463, Int.ofNat 472998202, Int.negSucc 111177192, Int.negSucc 109690632, Int.ofNat 85896931,
    Int.negSucc 6679605, Int.negSucc 22526888, Int.ofNat 13647671, Int.negSucc 1129717, Int.negSucc 2981187, Int.ofNat 1995688, Int.negSucc 456742, Int.negSucc 182665,
    Int.ofNat 212193, Int.negSucc 95469, Int.ofNat 19463, Int.ofNat 5000, Int.negSucc 6665, Int.ofNat 3617, Int.negSucc 1414, Int.ofNat 444,
    Int.negSucc 117, Int.ofNat 26, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4668488623429, Int.negSucc 4390649285086, Int.ofNat 7672681238638, Int.negSucc 42583898367585, Int.ofNat 91651433877076, Int.negSucc 106053816085381, Int.ofNat 61361563257422, Int.ofNat 13490476239199,
    Int.negSucc 67815564474459, Int.ofNat 77319195400291, Int.negSucc 55442954975271, Int.ofNat 28374173226427, Int.negSucc 10860661433582, Int.ofNat 3259546870321, Int.negSucc 800056778698, Int.ofNat 130491539987,
    Int.ofNat 15351680170, Int.negSucc 14712082560, Int.ofNat 12483677270, Int.negSucc 13778539720, Int.ofNat 14182483510, Int.negSucc 6007456898, Int.negSucc 6346946916, Int.ofNat 11634203186,
    Int.negSucc 17818569110, Int.ofNat 14402617802, Int.negSucc 5814917895, Int.negSucc 4680631936, Int.ofNat 16532810094, Int.negSucc 15463931183, Int.ofNat 5384765822, Int.ofNat 5610402061,
    Int.negSucc 14598868763, Int.ofNat 10964000295, Int.ofNat 3902547520, Int.negSucc 11573676975, Int.ofNat 4738958297, Int.ofNat 4266286506, Int.negSucc 4781960930, Int.ofNat 193135475,
    Int.ofNat 2108706525, Int.negSucc 1006297607, Int.negSucc 436832122, Int.ofNat 586929709, Int.negSucc 92361092, Int.negSucc 173501420, Int.ofNat 115109048, Int.ofNat 1827907,
    Int.negSucc 38291601, Int.ofNat 19850654, Int.ofNat 411702, Int.negSucc 5853208, Int.ofNat 3309857, Int.negSucc 480205, Int.negSucc 513485, Int.ofNat 432701,
    Int.negSucc 163893, Int.ofNat 17444, Int.ofNat 19877, Int.negSucc 16144, Int.ofNat 7394, Int.negSucc 2462, Int.ofNat 618, Int.negSucc 108,
    Int.ofNat 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10146087501564, Int.ofNat 2424783895024, Int.negSucc 49834752794532, Int.ofNat 77170176127534, Int.negSucc 53739142558118, Int.negSucc 10939619979079, Int.ofNat 76224509420287, Int.negSucc 105331909335369,
    Int.ofNat 92182172586660, Int.negSucc 57659832776539, Int.ofNat 26051562855800, Int.negSucc 7989115793976, Int.ofNat 1183896875010, Int.ofNat 333727129030, Int.negSucc 333055968994, Int.ofNat 133232979126,
    Int.negSucc 13822154681, Int.negSucc 6200022972, Int.negSucc 3934596894, Int.ofNat 1044777893, Int.ofNat 7326975641, Int.negSucc 13770956082, Int.ofNat 10715923368, Int.negSucc 7049386885,
    Int.ofNat 1628707648, Int.ofNat 5588853506, Int.negSucc 9416013005, Int.ofNat 11180311727, Int.negSucc 5804004562, Int.negSucc 3481125773, Int.ofNat 8441548885, Int.negSucc 8518195181,
    Int.ofNat 3099573554, Int.ofNat 5257275354, Int.negSucc 7835653084, Int.ofNat 1954002755, Int.ofNat 4203472642, Int.negSucc 3716246815, Int.negSucc 431386488, Int.ofNat 2178682291,
    Int.negSucc 799493439, Int.negSucc 659869107, Int.ofNat 654514374, Int.negSucc 20396276, Int.negSucc 254180560, Int.ofNat 131272368, Int.ofNat 26208553, Int.negSucc 58488367,
    Int.ofNat 22530969, Int.ofNat 5718243, Int.negSucc 9773793, Int.ofNat 4005252, Int.ofNat 231116, Int.negSucc 1137362, Int.ofNat 634962, Int.negSucc 136926,
    Int.negSucc 47878, Int.ofNat 56699, Int.negSucc 26731, Int.ofNat 7088, Int.negSucc 214, Int.negSucc 893, Int.ofNat 574, Int.negSucc 237,
    Int.ofNat 77, Int.negSucc 21, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8881512909528, Int.negSucc 1210055328288, Int.ofNat 31461179254203, Int.negSucc 26133284688440, Int.negSucc 24111104794398, Int.ofNat 79387328519457, Int.negSucc 94776252114992, Int.ofNat 64300944161293,
    Int.negSucc 18200768049812, Int.negSucc 12386410394406, Int.ofNat 19580827825446, Int.negSucc 13747770289169, Int.ofNat 6547937480600, Int.negSucc 2421506237278, Int.ofNat 759326342397, Int.negSucc 173405210394,
    Int.negSucc 2940095372, Int.ofNat 17220107497, Int.negSucc 4153017941, Int.ofNat 2771189377, Int.negSucc 6879451459, Int.ofNat 4029963750, Int.ofNat 1943578848, Int.negSucc 5545313312,
    Int.ofNat 7522933706, Int.negSucc 5914358802, Int.ofNat 3276450937, Int.ofNat 947567705, Int.negSucc 5684221452, Int.ofNat 6226171413, Int.negSucc 3088704177, Int.negSucc 1285537338,
    Int.ofNat 4626412675, Int.negSucc 4077864285, Int.negSucc 134397867, Int.ofNat 3405652732, Int.negSucc 2305469002, Int.negSucc 869994799, Int.ofNat 1924221693, Int.negSucc 489702367,
    Int.negSucc 814943033, Int.ofNat 655529384, Int.ofNat 73407618, Int.negSucc 337091942, Int.ofNat 140440329, Int.ofNat 62737102, Int.negSucc 86244554, Int.ofNat 24141590,
    Int.ofNat 15695874, Int.negSucc 16457509, Int.ofNat 4677414, Int.ofNat 1979184, Int.negSucc 2450154, Int.ofNat 976861, Int.negSucc 3606, Int.negSucc 224818,
    Int.ofNat 144512, Int.negSucc 46962, Int.ofNat 2522, Int.ofNat 6974, Int.negSucc 5111, Int.ofNat 2330, Int.negSucc 818, Int.ofNat 235,
    Int.negSucc 57, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1554725737718, Int.ofNat 859027705635, Int.ofNat 10518119487508, Int.negSucc 33465297537904, Int.ofNat 53577778225196, Int.negSucc 49110141830558, Int.ofNat 15906192718866, Int.ofNat 25342969576868,
    Int.negSucc 49141726895035, Int.ofNat 47559569981378, Int.negSucc 31370977550557, Int.ofNat 15074021891139, Int.negSucc 5390619756656, Int.ofNat 1461877059838, Int.negSucc 304216662426, Int.ofNat 36476983086,
    Int.ofNat 5510950169, Int.negSucc 3311938291, Int.ofNat 118581712, Int.ofNat 760125157, Int.negSucc 2530212982, Int.ofNat 4753765609, Int.negSucc 4653314033, Int.ofNat 3731963419,
    Int.negSucc 1243753764, Int.negSucc 1342838487, Int.ofNat 3102095237, Int.negSucc 4128742963, Int.ofNat 2709451487, Int.ofNat 242695577, Int.negSucc 2455790926, Int.ofNat 2838807226,
    Int.negSucc 1306101117, Int.negSucc 1050361133, Int.ofNat 2203913630, Int.negSucc 999627657, Int.negSucc 1031352929, Int.ofNat 1416473325, Int.negSucc 112129494, Int.negSucc 865006770,
    Int.ofNat 541626474, Int.ofNat 192187673, Int.negSucc 385248689, Int.ofNat 117909222, Int.ofNat 106192074, Int.negSucc 107366671, Int.ofNat 19155223, Int.ofNat 27935207,
    Int.negSucc 22604684, Int.ofNat 4262778, Int.ofNat 4333922, Int.negSucc 3859871, Int.ofNat 1201816, Int.ofNat 241976, Int.negSucc 446746, Int.ofNat 232118,
    Int.negSucc 54738, Int.negSucc 10810, Int.ofNat 17295, Int.negSucc 9485, Int.ofNat 3477, Int.negSucc 905, Int.ofNat 141, Int.ofNat 7,
    Int.negSucc 15, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p6 : List (List Int) := [
  [
    Int.ofNat 6730366261079, Int.ofNat 631731182530, Int.negSucc 28437766436671, Int.ofNat 40664135495321, Int.negSucc 21298711801398, Int.negSucc 18178087530553, Int.ofNat 50993030463596, Int.negSucc 59115007598640,
    Int.ofNat 45095455425223, Int.negSucc 24007946410658, Int.ofNat 8349374818995, Int.negSucc 1156151000329, Int.negSucc 661900926475, Int.ofNat 602304684826, Int.negSucc 290423499341, Int.ofNat 86169622288,
    Int.negSucc 962653101, Int.negSucc 9626832855, Int.ofNat 1435467780, Int.negSucc 303420081, Int.ofNat 3248112903, Int.negSucc 2635041860, Int.ofNat 195947437, Int.ofNat 1726816309,
    Int.negSucc 2462888319, Int.ofNat 2107397010, Int.negSucc 1631393202, Int.ofNat 443388540, Int.ofNat 1164345137, Int.negSucc 1887194429, Int.ofNat 1239703609, Int.ofNat 130482299,
    Int.negSucc 1055882661, Int.ofNat 974876481, Int.negSucc 84350414, Int.negSucc 827153310, Int.ofNat 773174297, Int.ofNat 174584584, Int.negSucc 769468915, Int.ofNat 364074091,
    Int.ofNat 299445315, Int.negSucc 402234980, Int.ofNat 70439814, Int.ofNat 160815017, Int.negSucc 124079097, Int.ofNat 2758132, Int.ofNat 46947060, Int.negSucc 27928726,
    Int.ofNat 149074, Int.ofNat 8870909, Int.negSucc 5316757, Int.ofNat 675126, Int.ofNat 1018555, Int.negSucc 801274, Int.ofNat 256517, Int.ofNat 19370,
    Int.negSucc 66899, Int.ofNat 38850, Int.negSucc 12344, Int.ofNat 1096, Int.ofNat 1329, Int.negSucc 1027, Int.ofNat 472, Int.negSucc 167,
    Int.ofNat 49, Int.negSucc 12, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2792901667535, Int.negSucc 2266626763065, Int.ofNat 13044510026758, Int.negSucc 5529379061769, Int.negSucc 21282017902288, Int.ofNat 45040737707547, Int.negSucc 44951965427593, Int.ofNat 22779730073036,
    Int.ofNat 2632478128733, Int.negSucc 15786212420597, Int.ofNat 15466552789862, Int.negSucc 9355030626801, Int.ofNat 4060157950319, Int.negSucc 1378096715377, Int.ofNat 395760802392, Int.negSucc 84193968158,
    Int.negSucc 586766629, Int.ofNat 6958715602, Int.ofNat 399648945, Int.negSucc 1290514977, Int.ofNat 178023360, Int.negSucc 627763047, Int.ofNat 1592408240, Int.negSucc 1857258527,
    Int.ofNat 986473261, Int.negSucc 108404847, Int.negSucc 482080845, Int.ofNat 923567205, Int.negSucc 903723997, Int.ofNat 339636992, Int.ofNat 374945887, Int.negSucc 585740986,
    Int.ofNat 203584301, Int.ofNat 267697573, Int.negSucc 443398157, Int.ofNat 189002450, Int.ofNat 325218556, Int.negSucc 527930552, Int.ofNat 131441148, Int.ofNat 351355321,
    Int.negSucc 349832232, Int.ofNat 5731516, Int.ofNat 199935994, Int.negSucc 127518180, Int.negSucc 17604917, Int.ofNat 66405391, Int.negSucc 32607348, Int.negSucc 5520914,
    Int.ofNat 14834258, Int.negSucc 7174445, Int.negSucc 234666, Int.ofNat 2264025, Int.negSucc 1359475, Int.ofNat 269218, Int.ofNat 165407, Int.negSucc 171558,
    Int.ofNat 76626, Int.negSucc 15292, Int.negSucc 4720, Int.ofNat 5994, Int.negSucc 3273, Int.ofNat 1286, Int.negSucc 402, Int.ofNat 103,
    Int.negSucc 21, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2923587134334, Int.ofNat 1604425359058, Int.ofNat 10024596315022, Int.negSucc 23656089474406, Int.ofNat 29119014207994, Int.negSucc 18901868158367, Int.negSucc 3158364667849, Int.ofNat 23753340816293,
    Int.negSucc 31758123294880, Int.ofNat 26690083553225, Int.negSucc 16057453681825, Int.ofNat 7111838839475, Int.negSucc 2301407114082, Int.ofNat 523801197138, Int.negSucc 71981659953, Int.ofNat 674258742,
    Int.ofNat 235179275, Int.ofNat 1705432786, Int.negSucc 535751776, Int.ofNat 462867306, Int.negSucc 1352952353, Int.ofNat 1254204741, Int.negSucc 641394064, Int.ofNat 19510283,
    Int.ofNat 326614007, Int.negSucc 443093145, Int.ofNat 540561192, Int.negSucc 454802895, Int.ofNat 122334550, Int.ofNat 220669066, Int.negSucc 213904036, Int.negSucc 81132022,
    Int.ofNat 196290430, Int.negSucc 29712502, Int.negSucc 158256642, Int.ofNat 267361256, Int.negSucc 223112608, Int.negSucc 65089825, Int.ofNat 336734485, Int.negSucc 244906132,
    Int.negSucc 75806163, Int.ofNat 223831797, Int.negSucc 106593022, Int.negSucc 50664279, Int.ofNat 83621971, Int.negSucc 29647667, Int.negSucc 15653335, Int.ofNat 20776404,
    Int.negSucc 7335854, Int.negSucc 2257404, Int.ofNat 3671161, Int.negSucc 1664850, Int.ofNat 59407, Int.ofNat 390016, Int.negSucc 267355, Int.ofNat 85881,
    Int.ofNat 534, Int.negSucc 17326, Int.ofNat 11227, Int.negSucc 4380, Int.ofNat 1098, Int.negSucc 94, Int.negSucc 71, Int.ofNat 49,
    Int.negSucc 19, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3476989998105, Int.ofNat 1008367488326, Int.negSucc 15711039679567, Int.ofNat 19587301347222, Int.negSucc 5351332760406, Int.negSucc 17084113380613, Int.ofNat 31452519082855, Int.negSucc 30261269789023,
    Int.ofNat 18736109262848, Int.negSucc 6806892514872, Int.ofNat 153133640695, Int.ofNat 1590438584519, Int.negSucc 1198618924531, Int.ofNat 572730635887, Int.negSucc 214733831823, Int.ofNat 55632269397,
    Int.negSucc 409486141, Int.negSucc 5080129816, Int.negSucc 288743993, Int.ofNat 813577354, Int.ofNat 619777002, Int.negSucc 597278364, Int.negSucc 262549202, Int.ofNat 682631459,
    Int.negSucc 480606707, Int.ofNat 260801512, Int.negSucc 222297620, Int.ofNat 143353710, Int.ofNat 51064263, Int.negSucc 149739763, Int.ofNat 45456118, Int.ofNat 1279114,
    Int.ofNat 150413989, Int.negSucc 229126648, Int.ofNat 101569419, Int.ofNat 58811132, Int.negSucc 175886374, Int.ofNat 226118838, Int.negSucc 99840742, Int.negSucc 131935241,
    Int.ofNat 209140308, Int.negSucc 68809151, Int.negSucc 84485060, Int.ofNat 97074089, Int.negSucc 21132979, Int.negSucc 31018023, Int.ofNat 28458674, Int.negSucc 5828688,
    Int.negSucc 6553454, Int.ofNat 6035653, Int.negSucc 1737973, Int.negSucc 671362, Int.ofNat 904272, Int.negSucc 403652, Int.ofNat 38667, Int.ofNat 68048,
    Int.negSucc 52823, Int.ofNat 20735, Int.negSucc 3492, Int.negSucc 1452, Int.ofNat 1569, Int.negSucc 822, Int.ofNat 319, Int.negSucc 101,
    Int.ofNat 27, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 89228911852, Int.negSucc 1996101685146, Int.ofNat 3406245692695, Int.ofNat 3501725411026, Int.negSucc 16462223097878, Int.ofNat 24012218605347, Int.negSucc 18310416607469, Int.ofNat 3561655310211,
    Int.ofNat 9331884213980, Int.negSucc 13634983795497, Int.ofNat 10755120856589, Int.negSucc 5832122001625, Int.ofNat 2322810632463, Int.negSucc 717099467018, Int.ofNat 184519497306, Int.negSucc 36565071811,
    Int.ofNat 728683809, Int.ofNat 2092371350, Int.ofNat 273667562, Int.negSucc 684917554, Int.ofNat 334944831, Int.negSucc 263005587, Int.ofNat 410338992, Int.negSucc 416320138,
    Int.ofNat 246097585, Int.negSucc 89391581, Int.negSucc 19838461, Int.ofNat 136849685, Int.negSucc 205424158, Int.ofNat 160448430, Int.negSucc 102376012, Int.ofNat 124182415,
    Int.negSucc 87157618, Int.negSucc 79915647, Int.ofNat 190558889, Int.negSucc 158856623, Int.ofNat 76572919, Int.ofNat 34544876, Int.negSucc 151590857, Int.ofNat 149388534,
    Int.negSucc 8421124, Int.negSucc 108692553, Int.ofNat 89753279, Int.negSucc 1414059, Int.negSucc 45862736, Int.ofNat 31536868, Int.negSucc 1091429, Int.negSucc 11801575,
    Int.ofNat 8100775, Int.negSucc 1239314, Int.negSucc 1787816, Int.ofNat 1549044, Int.negSucc 519080, Int.negSucc 66651, Int.ofNat 174567, Int.negSucc 101931,
    Int.ofNat 30513, Int.ofNat 283, Int.negSucc 6053, Int.ofNat 4072, Int.negSucc 1773, Int.ofNat 587, Int.negSucc 153, Int.ofNat 30,
    Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2342239444696, Int.ofNat 751790550886, Int.ofNat 8149606216836, Int.negSucc 15073855109772, Int.ofNat 13737099077932, Int.negSucc 3523668743500, Int.negSucc 9656878528585, Int.ofNat 18148023773711,
    Int.negSucc 18555173328362, Int.ofNat 13258486906378, Int.negSucc 6947624522125, Int.ofNat 2637265408774, Int.negSucc 664970492304, Int.ofNat 66660293798, Int.ofNat 27563434233, Int.negSucc 13353756658,
    Int.negSucc 377164670, Int.ofNat 1699492476, Int.ofNat 250742647, Int.negSucc 148298014, Int.negSucc 610058307, Int.ofNat 515776747, Int.negSucc 78711778, Int.negSucc 108366073,
    Int.ofNat 86300697, Int.negSucc 99939116, Int.ofNat 209749688, Int.negSucc 258082512, Int.ofNat 151184102, Int.negSucc 3710319, Int.negSucc 36852264, Int.ofNat 45504293,
    Int.negSucc 140560987, Int.ofNat 183001292, Int.negSucc 63384294, Int.negSucc 66814060, Int.ofNat 106606172, Int.negSucc 108180833, Int.ofNat 64969740, Int.ofNat 41497963,
    Int.negSucc 111522348, Int.ofNat 65827176, Int.ofNat 25539166, Int.negSucc 58458441, Int.ofNat 27141485, Int.ofNat 9596575, Int.negSucc 18086816, Int.ofNat 8013748,
    Int.ofNat 1398221, Int.negSucc 3624168, Int.ofNat 1919066, Int.negSucc 185300, Int.negSucc 408843, Int.ofNat 317752, Int.negSucc 110936, Int.ofNat 1228,
    Int.ofNat 22773, Int.negSucc 15287, Int.ofNat 5854, Int.negSucc 1214, Int.negSucc 132, Int.ofNat 256, Int.negSucc 141, Int.ofNat 55,
    Int.negSucc 17, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1556952787646, Int.negSucc 29549633956, Int.negSucc 4784474282790, Int.ofNat 3563173830430, Int.ofNat 5134818232678, Int.negSucc 14505205130951, Int.ofNat 16964265887846, Int.negSucc 11555680732381,
    Int.ofNat 3475503235441, Int.ofNat 1928329505774, Int.negSucc 3275784091342, Int.ofNat 2330657504680, Int.negSucc 1109595584444, Int.ofNat 404050044783, Int.negSucc 123583351484, Int.ofNat 28612094549,
    Int.negSucc 782127885, Int.negSucc 2017816934, Int.negSucc 111097799, Int.ofNat 429786168, Int.ofNat 44562211, Int.negSucc 81309099, Int.negSucc 151593965, Int.ofNat 265830445,
    Int.negSucc 205165027, Int.ofNat 132775177, Int.negSucc 96403145, Int.ofNat 18864146, Int.ofNat 88885750, Int.negSucc 132752469, Int.ofNat 104655780, Int.negSucc 89505264,
    Int.ofNat 65025383, Int.ofNat 35358895, Int.negSucc 121739262, Int.ofNat 102522273, Int.negSucc 37605801, Int.negSucc 16391692, Int.ofNat 66966159, Int.negSucc 81730374,
    Int.ofNat 26234144, Int.ofNat 44713765, Int.negSucc 56276299, Int.ofNat 15333287, Int.ofNat 19759411, Int.negSucc 21286872, Int.ofNat 5655044, Int.ofNat 4907494,
    Int.negSucc 5395370, Int.ofNat 1858566, Int.ofNat 531136, Int.negSucc 923812, Int.ofNat 465883, Int.negSucc 63584, Int.negSucc 75768, Int.ofNat 66955,
    Int.negSucc 28797, Int.ofNat 5628, Int.ofNat 1841, Int.negSucc 2329, Int.ofNat 1302, Int.negSucc 531, Int.ofNat 175, Int.negSucc 48,
    Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 649486040413, Int.negSucc 538488856904, Int.negSucc 2166744514345, Int.ofNat 6493240227423, Int.negSucc 9565811061221, Int.ofNat 7928878503317, Int.negSucc 1498889835746, Int.negSucc 5763688559795,
    Int.ofNat 9541766280556, Int.negSucc 8794734323783, Int.ofNat 5635369702735, Int.negSucc 2632242315897, Int.ofNat 899345923185, Int.negSucc 223194878140, Int.ofNat 41356456925, Int.negSucc 6507471571,
    Int.ofNat 824928203, Int.ofNat 222023277, Int.negSucc 209823514, Int.negSucc 185624374, Int.ofNat 358132772, Int.negSucc 188449578, Int.ofNat 50946588, Int.negSucc 50277934,
    Int.ofNat 48583857, Int.ofNat 14279543, Int.negSucc 102600981, Int.ofNat 144216093, Int.negSucc 106770590, Int.ofNat 32681579, Int.ofNat 4632910, Int.negSucc 21285132,
    Int.ofNat 76015948, Int.negSucc 106667571, Int.ofNat 45403081, Int.ofNat 32337838, Int.negSucc 56532394, Int.ofNat 55035786, Int.negSucc 38960971, Int.negSucc 8783309,
    Int.ofNat 51901201, Int.negSucc 41958165, Int.negSucc 2038814, Int.ofNat 27130621, Int.negSucc 18427873, Int.negSucc 181319, Int.ofNat 8097795, Int.negSucc 5355988,
    Int.ofNat 611782, Int.ofNat 1410245, Int.negSucc 1135412, Int.ofNat 342119, Int.ofNat 86570, Int.negSucc 148401, Int.ofNat 79383, Int.negSucc 19642,
    Int.negSucc 3819, Int.ofNat 6541, Int.negSucc 3696, Int.ofNat 1349, Int.negSucc 315, Int.ofNat 16, Int.ofNat 26, Int.negSucc 16,
    Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc2_p7 : List (List Int) := [
  [
    Int.negSucc 1234629819075, Int.ofNat 1393413140635, Int.ofNat 496319711941, Int.negSucc 665963763508, Int.negSucc 1836985018413, Int.ofNat 5355727004594, Int.negSucc 7307412110366, Int.ofNat 6565967817381,
    Int.negSucc 4100470877474, Int.ofNat 1659932959366, Int.negSucc 253458270289, Int.negSucc 184545117421, Int.ofNat 172262286591, Int.negSucc 83296256194, Int.ofNat 30204220849, Int.negSucc 7926455158,
    Int.ofNat 402529928, Int.ofNat 600928795, Int.negSucc 82696439, Int.negSucc 28466120, Int.negSucc 49587622, Int.ofNat 26500809, Int.ofNat 38579826, Int.negSucc 79209055,
    Int.ofNat 87683810, Int.negSucc 83591522, Int.ofNat 68985352, Int.negSucc 26307494, Int.negSucc 31228568, Int.ofNat 61924469, Int.negSucc 56638869, Int.ofNat 51391866,
    Int.negSucc 39930157, Int.negSucc 10349296, Int.ofNat 59084623, Int.negSucc 55556316, Int.ofNat 24398902, Int.ofNat 2313004, Int.negSucc 27850086, Int.ofNat 40769639,
    Int.negSucc 20609965, Int.negSucc 14199366, Int.ofNat 26746608, Int.negSucc 12257821, Int.negSucc 5283856, Int.ofNat 9580426, Int.negSucc 4302302, Int.negSucc 875143,
    Int.ofNat 2151678, Int.negSucc 1136955, Int.ofNat 76917, Int.ofNat 285480, Int.negSucc 212021, Int.ofNat 66959, Int.ofNat 7641, Int.negSucc 20878,
    Int.ofNat 12454, Int.negSucc 4100, Int.ofNat 339, Int.ofNat 529, Int.negSucc 423, Int.ofNat 205, Int.negSucc 77, Int.ofNat 24,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 433199438315, Int.negSucc 798456230150, Int.ofNat 1040538508465, Int.negSucc 2113188311222, Int.ofNat 3426695348739, Int.negSucc 3614310213433, Int.ofNat 2078378062002, Int.ofNat 267558528089,
    Int.negSucc 1940028155870, Int.ofNat 2253001120598, Int.negSucc 1618766900636, Int.ofNat 819901719787, Int.negSucc 302667492224, Int.ofNat 83943263414, Int.negSucc 19305585473, Int.ofNat 4043836148,
    Int.negSucc 355872556, Int.negSucc 292173770, Int.ofNat 83464279, Int.ofNat 123039451, Int.negSucc 131752872, Int.ofNat 49305910, Int.negSucc 22837021, Int.ofNat 42215473,
    Int.negSucc 35903323, Int.negSucc 2713337, Int.ofNat 43046569, Int.negSucc 60536298, Int.ofNat 51074467, Int.negSucc 26034630, Int.ofNat 6127743, Int.ofNat 9821795,
    Int.negSucc 36460873, Int.ofNat 50538345, Int.negSucc 27147729, Int.negSucc 7099363, Int.ofNat 23441336, Int.negSucc 27593856, Int.ofNat 22306710, Int.negSucc 1647124,
    Int.negSucc 19753671, Int.ofNat 20474651, Int.negSucc 4215631, Int.negSucc 8569350, Int.ofNat 8531475, Int.negSucc 2203988, Int.negSucc 1986990, Int.ofNat 2205392,
    Int.negSucc 813283, Int.negSucc 163802, Int.ofNat 359069, Int.negSucc 197308, Int.ofNat 37426, Int.ofNat 24684, Int.negSucc 25737, Int.ofNat 11900,
    Int.negSucc 2614, Int.negSucc 588, Int.ofNat 875, Int.negSucc 484, Int.ofNat 184, Int.negSucc 51, Int.ofNat 10, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 218191760221, Int.negSucc 440225070455, Int.ofNat 445290734017, Int.negSucc 474815330625, Int.ofNat 606046756040, Int.negSucc 868544191542, Int.ofNat 1139768599731, Int.negSucc 1220756867842,
    Int.ofNat 1028945287812, Int.negSucc 673864069876, Int.ofNat 339104679700, Int.negSucc 129599319459, Int.ofNat 37832941976, Int.negSucc 9079184987, Int.ofNat 1985285671, Int.negSucc 240929017,
    Int.negSucc 84464711, Int.negSucc 3247910, Int.ofNat 86996748, Int.negSucc 68046578, Int.ofNat 10259012, Int.ofNat 15714070, Int.negSucc 12548737, Int.ofNat 17902232,
    Int.negSucc 35251044, Int.ofNat 43488305, Int.negSucc 33963197, Int.ofNat 12474720, Int.ofNat 9708901, Int.negSucc 23466578, Int.ofNat 27725522, Int.negSucc 28691334,
    Int.ofNat 21352489, Int.ofNat 1141532, Int.negSucc 22208187, Int.ofNat 24952253, Int.negSucc 16023370, Int.ofNat 4344224, Int.ofNat 9304288, Int.negSucc 17558221,
    Int.ofNat 11731549, Int.ofNat 1834109, Int.negSucc 9149284, Int.ofNat 6348055, Int.negSucc 332722, Int.negSucc 2566217, Int.ofNat 1982430, Int.negSucc 460801,
    Int.negSucc 352159, Int.ofNat 392880, Int.negSucc 169082, Int.ofNat 7540, Int.ofNat 39395, Int.negSucc 29091, Int.ofNat 10787, Int.negSucc 993,
    Int.negSucc 1532, Int.ofNat 1216, Int.negSucc 538, Int.ofNat 156, Int.negSucc 22, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 281440643004, Int.ofNat 560073238014, Int.negSucc 551433226595, Int.ofNat 537004750691, Int.negSucc 514806587127, Int.ofNat 475337695776, Int.negSucc 405238474524, Int.ofNat 303464700181,
    Int.negSucc 190798860153, Int.ofNat 97012649632, Int.negSucc 38730569144, Int.ofNat 12021585581, Int.negSucc 3042493201, Int.ofNat 683007359, Int.negSucc 95866174, Int.negSucc 19692660,
    Int.negSucc 700112, Int.ofNat 16601733, Int.negSucc 1222518, Int.negSucc 22533196, Int.ofNat 31702601, Int.negSucc 26705422, Int.ofNat 22190498, Int.negSucc 19371412,
    Int.ofNat 11792562, Int.ofNat 1738225, Int.negSucc 15733972, Int.ofNat 23920390, Int.negSucc 24157795, Int.ofNat 17337032, Int.negSucc 7475133, Int.negSucc 3284516,
    Int.ofNat 14954058, Int.negSucc 20787103, Int.ofNat 14665479, Int.negSucc 2759945, Int.negSucc 6589152, Int.ofNat 11755071, Int.negSucc 11277584, Int.ofNat 3835874,
    Int.ofNat 5076689, Int.negSucc 7750022, Int.ofNat 3781005, Int.ofNat 1046070, Int.negSucc 2640146, Int.ofNat 1562067, Int.negSucc 125722, Int.negSucc 472657,
    Int.ofNat 385395, Int.negSucc 129854, Int.negSucc 20167, Int.ofNat 50309, Int.negSucc 30416, Int.ofNat 9080, Int.ofNat 658, Int.negSucc 2407,
    Int.ofNat 1513, Int.negSucc 573, Int.ofNat 122, Int.ofNat 10, Int.negSucc 23, Int.ofNat 13, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 84232786343, Int.negSucc 165392012681, Int.ofNat 156260160976, Int.negSucc 141338865642, Int.ofNat 121079687960, Int.negSucc 96296129889, Int.ofNat 68998910766, Int.negSucc 42926686572,
    Int.ofNat 22307274278, Int.negSucc 9341842132, Int.ofNat 3084107684, Int.negSucc 814286886, Int.ofNat 173797232, Int.negSucc 10958262, Int.negSucc 22549274, Int.ofNat 18209578,
    Int.negSucc 14789709, Int.ofNat 16969857, Int.negSucc 19740527, Int.ofNat 16205671, Int.negSucc 8441098, Int.ofNat 527981, Int.ofNat 5727759, Int.negSucc 11569759,
    Int.ofNat 16704887, Int.negSucc 18496136, Int.ofNat 15651897, Int.negSucc 8711235, Int.negSucc 9405, Int.ofNat 7839962, Int.negSucc 12619828, Int.ofNat 13861902,
    Int.negSucc 10688014, Int.ofNat 2757114, Int.ofNat 5606775, Int.negSucc 9490557, Int.ofNat 8618097, Int.negSucc 4523119, Int.negSucc 1361098, Int.ofNat 5696625,
    Int.negSucc 5335722, Int.ofNat 1475417, Int.ofNat 1807486, Int.negSucc 2318537, Int.ofNat 1050196, Int.ofNat 149141, Int.negSucc 520400, Int.ofNat 342094,
    Int.negSucc 84434, Int.negSucc 43218, Int.ofNat 56488, Int.negSucc 29516, Int.ofNat 6854, Int.ofNat 2223, Int.negSucc 3136, Int.ofNat 1731,
    Int.negSucc 582, Int.ofNat 81, Int.ofNat 43, Int.negSucc 41, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14845981982, Int.ofNat 28832288329, Int.negSucc 26348248439, Int.ofNat 22510783004, Int.negSucc 17764118582, Int.ofNat 12695502430, Int.negSucc 7994685950, Int.ofNat 4285902666,
    Int.negSucc 1884366662, Int.ofNat 654416877, Int.negSucc 172603420, Int.ofNat 26904104, Int.ofNat 9394363, Int.negSucc 14665197, Int.ofNat 11098249, Int.negSucc 6522697,
    Int.ofNat 3594151, Int.ofNat 191539, Int.negSucc 4360771, Int.ofNat 9129816, Int.negSucc 12264409, Int.ofNat 13432066, Int.negSucc 12887637, Int.ofNat 10527649,
    Int.negSucc 6503089, Int.ofNat 960592, Int.ofNat 4680748, Int.negSucc 8934125, Int.ofNat 10692302, Int.negSucc 9444434, Int.ofNat 5760932, Int.negSucc 757590,
    Int.negSucc 4370761, Int.ofNat 7537400, Int.negSucc 7026533, Int.ofNat 3695281, Int.ofNat 341237, Int.negSucc 3533106, Int.ofNat 4549226, Int.negSucc 2815397,
    Int.negSucc 168940, Int.ofNat 1982487, Int.negSucc 1760761, Int.ofNat 551391, Int.ofNat 334997, Int.negSucc 501800, Int.ofNat 273834, Int.negSucc 38800,
    Int.negSucc 59646, Int.ofNat 57660, Int.negSucc 26549, Int.ofNat 4288, Int.ofNat 3585, Int.negSucc 3656, Int.ofNat 1848, Int.negSucc 560,
    Int.ofNat 36, Int.ofNat 75, Int.negSucc 58, Int.ofNat 27, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1882332022, Int.negSucc 3620135092, Int.ofNat 3211919580, Int.negSucc 2609572454, Int.ofNat 1916110145, Int.negSucc 1245284209, Int.ofNat 696401303, Int.negSucc 323083032,
    Int.ofNat 119376724, Int.negSucc 33415891, Int.ofNat 6594127, Int.negSucc 1053987, Int.ofNat 1828136, Int.negSucc 4314869, Int.ofNat 6606740, Int.negSucc 8344422,
    Int.ofNat 9416439, Int.negSucc 10056108, Int.ofNat 9725683, Int.negSucc 8408413, Int.ofNat 5915809, Int.negSucc 2744526, Int.negSucc 696885, Int.ofNat 4028978,
    Int.negSucc 6615016, Int.ofNat 7958333, Int.negSucc 7558101, Int.ofNat 5483468, Int.negSucc 2239951, Int.negSucc 1341333, Int.ofNat 4214870, Int.negSucc 5641671,
    Int.ofNat 5177313, Int.negSucc 2862022, Int.negSucc 215198, Int.ofNat 2570046, Int.negSucc 3423628, Int.ofNat 2689039, Int.negSucc 820271, Int.negSucc 1036499,
    Int.ofNat 1722353, Int.negSucc 1133311, Int.ofNat 145264, Int.ofNat 422970, Int.negSucc 432663, Int.ofNat 194143, Int.ofNat 1290, Int.negSucc 68397,
    Int.ofNat 54244, Int.negSucc 21989, Int.ofNat 1635, Int.ofNat 4638, Int.negSucc 3930, Int.ofNat 1851, Int.negSucc 504, Int.negSucc 10,
    Int.ofNat 103, Int.negSucc 72, Int.ofNat 33, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 189480783, Int.ofNat 361328038, Int.negSucc 312428196, Int.ofNat 243251730, Int.negSucc 168486191, Int.ofNat 102310889, Int.negSucc 53979576, Int.ofNat 25531279,
    Int.negSucc 12515988, Int.ofNat 8172902, Int.negSucc 7200000, Int.ofNat 7155618, Int.negSucc 7115726, Int.ofNat 6775847, Int.negSucc 5983100, Int.ofNat 4796182,
    Int.negSucc 3252658, Int.ofNat 1407246, Int.ofNat 620447, Int.negSucc 2642029, Int.ofNat 4366388, Int.negSucc 5524188, Int.ofNat 5915610, Int.negSucc 5420491,
    Int.ofNat 4044326, Int.negSucc 1977447, Int.negSucc 394903, Int.ofNat 2536318, Int.negSucc 3943886, Int.ofNat 4256366, Int.negSucc 3412004, Int.ofNat 1701657,
    Int.ofNat 354647, Int.negSucc 2026907, Int.ofNat 2669521, Int.negSucc 2184198, Int.ofNat 969544, Int.ofNat 383251, Int.negSucc 1242437, Int.ofNat 1232900,
    Int.negSucc 571436, Int.negSucc 126686, Int.ofNat 423804, Int.negSucc 334176, Int.ofNat 116200, Int.ofNat 31556, Int.negSucc 69536, Int.ofNat 47234,
    Int.negSucc 16516, Int.negSucc 825, Int.ofNat 5309, Int.negSucc 3951, Int.ofNat 1747, Int.negSucc 421, Int.negSucc 57, Int.ofNat 127,
    Int.negSucc 83, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p8 : List (List Int) := [
  [
    Int.ofNat 17830708, Int.negSucc 33958297, Int.ofNat 29224150, Int.negSucc 22815209, Int.ofNat 16191269, Int.negSucc 10736437, Int.ofNat 6964723, Int.negSucc 4796952,
    Int.ofNat 3564995, Int.negSucc 2731889, Int.ofNat 1923666, Int.negSucc 1049144, Int.ofNat 78395, Int.ofNat 967046, Int.negSucc 1999251, Int.ofNat 2969099,
    Int.negSucc 3745421, Int.ofNat 4280697, Int.negSucc 4434276, Int.ofNat 4178437, Int.negSucc 3455017, Int.ofNat 2335524, Int.negSucc 932695, Int.negSucc 569759,
    Int.ofNat 1920335, Int.negSucc 2882839, Int.ofNat 3237532, Int.negSucc 2905219, Int.ofNat 1959008, Int.negSucc 633596, Int.negSucc 705594, Int.ofNat 1690496,
    Int.negSucc 2046054, Int.ofNat 1685002, Int.negSucc 814127, Int.negSucc 156724, Int.ofNat 844972, Int.negSucc 1026101, Int.ofNat 706730, Int.negSucc 155954,
    Int.negSucc 261692, Int.ofNat 362225, Int.negSucc 227997, Int.ofNat 50276, Int.ofNat 49950, Int.negSucc 64193, Int.ofNat 37994, Int.negSucc 10873,
    Int.negSucc 2849, Int.ofNat 5570, Int.negSucc 3741, Int.ofNat 1552, Int.negSucc 319, Int.negSucc 101, Int.ofNat 144, Int.negSucc 89,
    Int.ofNat 41, Int.negSucc 15, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 727971, Int.ofNat 1289474, Int.negSucc 844275, Int.ofNat 227936, Int.ofNat 415204, Int.negSucc 996718, Int.ofNat 1472322, Int.negSucc 1874603,
    Int.ofNat 2226033, Int.negSucc 2556743, Int.ofNat 2843647, Int.negSucc 3075763, Int.ofNat 3208131, Int.negSucc 3216956, Int.ofNat 3061081, Int.negSucc 2725798,
    Int.ofNat 2200346, Int.negSucc 1500291, Int.ofNat 666630, Int.ofNat 233587, Int.negSucc 1101607, Int.ofNat 1828364, Int.negSucc 2302329, Int.ofNat 2438134,
    Int.negSucc 2194309, Int.ofNat 1598552, Int.negSucc 753279, Int.negSucc 169717, Int.ofNat 968951, Int.negSucc 1459391, Int.ofNat 1529687, Int.negSucc 1188565,
    Int.ofNat 562909, Int.ofNat 123530, Int.negSucc 626773, Int.ofNat 799127, Int.negSucc 640282, Int.ofNat 276692, Int.ofNat 90397, Int.negSucc 286043,
    Int.ofNat 268503, Int.negSucc 131878, Int.ofNat 2244, Int.ofNat 56775, Int.negSucc 54279, Int.ofNat 27980, Int.negSucc 5724, Int.negSucc 4270,
    Int.ofNat 5440, Int.negSucc 3345, Int.ofNat 1295, Int.negSucc 208, Int.negSucc 137, Int.ofNat 154, Int.negSucc 92, Int.ofNat 41,
    Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1196783, Int.ofNat 2420282, Int.negSucc 2412447, Int.ofNat 2440530, Int.negSucc 2411997, Int.ofNat 2389131, Int.negSucc 2296750, Int.ofNat 2188428,
    Int.negSucc 2009677, Int.ofNat 1791780, Int.negSucc 1504913, Int.ofNat 1157996, Int.negSucc 756577, Int.ofNat 295159, Int.ofNat 181219, Int.negSucc 679845,
    Int.ofNat 1124867, Int.negSucc 1514757, Int.ofNat 1767403, Int.negSucc 1874088, Int.ofNat 1784989, Int.negSucc 1506415, Int.ofNat 1057250, Int.negSucc 486510,
    Int.negSucc 115855, Int.ofNat 660261, Int.negSucc 1040904, Int.ofNat 1189732, Int.negSucc 1080096, Int.ofNat 746857, Int.negSucc 285874, Int.negSucc 174104,
    Int.ofNat 505172, Int.negSucc 622352, Int.ofNat 520210, Int.negSucc 274019, Int.ofNat 569, Int.ofNat 190180, Int.negSucc 240274, Int.ofNat 170267,
    Int.negSucc 56960, Int.negSucc 26623, Int.ofNat 54216, Int.negSucc 42033, Int.ofNat 18487, Int.negSucc 1548, Int.negSucc 5025, Int.ofNat 4983,
    Int.negSucc 2826, Int.ofNat 1008, Int.negSucc 101, Int.negSucc 164, Int.ofNat 156, Int.negSucc 90, Int.ofNat 40, Int.negSucc 15,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 174382, Int.negSucc 338255, Int.ofNat 297394, Int.negSucc 234192, Int.ofNat 140588, Int.negSucc 23180, Int.negSucc 121071, Int.ofNat 286959,
    Int.negSucc 469865, Int.ofNat 665654, Int.negSucc 859884, Int.ofNat 1048063, Int.negSucc 1206042, Int.ofNat 1328461, Int.negSucc 1386520, Int.ofNat 1376566,
    Int.negSucc 1276288, Int.ofNat 1090430, Int.negSucc 817492, Int.ofNat 478952, Int.negSucc 103083, Int.negSucc 270229, Int.ofNat 591720, Int.negSucc 818595,
    Int.ofNat 911873, Int.negSucc 857792, Int.ofNat 665353, Int.negSucc 374375, Int.ofNat 47682, Int.ofNat 242438, Int.negSucc 430925, Int.ofNat 481422,
    Int.negSucc 396844, Int.ofNat 220876, Int.negSucc 23576, Int.negSucc 126957, Int.ofNat 190054, Int.negSucc 164829, Int.ofNat 86978, Int.negSucc 7193,
    Int.negSucc 38757, Int.ofNat 45499, Int.negSucc 29568, Int.ofNat 10454, Int.ofNat 1412, Int.negSucc 5156, Int.ofNat 4295, Int.negSucc 2250,
    Int.ofNat 722, Int.negSucc 6, Int.negSucc 179, Int.ofNat 152, Int.negSucc 85, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 529512, Int.negSucc 1076410, Int.ofNat 1066295, Int.negSucc 1088340, Int.ofNat 1081984, Int.negSucc 1099746, Int.ofNat 1087453, Int.negSucc 1085789,
    Int.ofNat 1052382, Int.negSucc 1011877, Int.ofNat 939376, Int.negSucc 841448, Int.ofNat 715200, Int.negSucc 551512, Int.ofNat 370596, Int.negSucc 155543,
    Int.negSucc 55158, Int.ofNat 275143, Int.negSucc 459504, Int.ofNat 611115, Int.negSucc 695568, Int.ofNat 708738, Int.negSucc 642605, Int.ofNat 500961,
    Int.negSucc 307548, Int.ofNat 86043, Int.ofNat 121619, Int.negSucc 282203, Int.ofNat 366454, Int.negSucc 363002, Int.ofNat 281961, Int.negSucc 151566,
    Int.ofNat 12457, Int.ofNat 95811, Int.negSucc 147696, Int.ofNat 139971, Int.negSucc 90295, Int.ofNat 28032, Int.ofNat 19394, Int.negSucc 38754,
    Int.ofNat 33994, Int.negSucc 18506, Int.ofNat 4382, Int.ofNat 3150, Int.negSucc 4788, Int.ofNat 3484, Int.negSucc 1681, Int.ofNat 464,
    Int.ofNat 67, Int.negSucc 183, Int.ofNat 141, Int.negSucc 77, Int.ofNat 34, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 276984, Int.ofNat 554910, Int.negSucc 533277, Int.ofNat 512345, Int.negSucc 469138, Int.ofNat 423459, Int.negSucc 356889, Int.ofNat 283910,
    Int.negSucc 193944, Int.ofNat 95011, Int.ofNat 12807, Int.negSucc 128013, Int.ofNat 238824, Int.negSucc 349035, Int.ofNat 437542, Int.negSucc 511344,
    Int.ofNat 546798, Int.negSucc 552363, Int.ofNat 511761, Int.negSucc 434848, Int.ofNat 321227, Int.negSucc 183523, Int.ofNat 37972, Int.ofNat 100303,
    Int.negSucc 209020, Int.ofNat 276444, Int.negSucc 291466, Int.ofNat 255876, Int.negSucc 180254, Int.ofNat 83218, Int.ofNat 11473, Int.negSucc 82795,
    Int.ofNat 117093, Int.negSucc 112530, Int.ofNat 78995, Int.negSucc 33655, Int.negSucc 5948, Int.ofNat 28371, Int.negSucc 31761, Int.ofNat 22493,
    Int.negSucc 9801, Int.ofNat 348, Int.ofNat 3841, Int.negSucc 4087, Int.ofNat 2654, Int.negSucc 1166, Int.ofNat 250, Int.ofNat 118,
    Int.negSucc 176, Int.ofNat 126, Int.negSucc 67, Int.ofNat 30, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 121434, Int.ofNat 254487, Int.negSucc 252925, Int.ofNat 273654, Int.negSucc 281384, Int.ofNat 308360, Int.negSucc 322628, Int.ofNat 350522,
    Int.negSucc 365988, Int.ofNat 386601, Int.negSucc 394961, Int.ofNat 397805, Int.negSucc 388639, Int.ofNat 363496, Int.negSucc 327467, Int.ofNat 269435,
    Int.negSucc 204166, Int.ofNat 119974, Int.negSucc 36523, Int.negSucc 51877, Int.ofNat 127312, Int.negSucc 187647, Int.ofNat 223067, Int.negSucc 228939,
    Int.ofNat 206971, Int.negSucc 158460, Int.ofNat 94868, Int.negSucc 25969, Int.negSucc 34614, Int.ofNat 76585, Int.negSucc 94206, Int.ofNat 87398,
    Int.negSucc 62561, Int.ofNat 29746, Int.ofNat 342, Int.negSucc 19961, Int.ofNat 26441, Int.negSucc 22222, Int.ofNat 12821, Int.negSucc 3742,
    Int.negSucc 1889, Int.ofNat 3760, Int.negSucc 3229, Int.ofNat 1889, Int.negSucc 737, Int.ofNat 88, Int.ofNat 145, Int.negSucc 161,
    Int.ofNat 108, Int.negSucc 57, Int.ofNat 25, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 181980, Int.negSucc 371096, Int.ofNat 359161, Int.negSucc 360438, Int.ofNat 343215, Int.negSucc 336102, Int.ofNat 311968, Int.negSucc 293140,
    Int.ofNat 260239, Int.negSucc 226975, Int.ofNat 184601, Int.negSucc 136855, Int.ofNat 87103, Int.negSucc 29693, Int.negSucc 21204, Int.ofNat 77529,
    Int.negSucc 119231, Int.ofNat 159533, Int.negSucc 180107, Int.ofNat 190799, Int.negSucc 182111, Int.ofNat 158960, Int.negSucc 123239, Int.ofNat 77240,
    Int.negSucc 30332, Int.negSucc 14726, Int.ofNat 48969, Int.negSucc 69716, Int.ofNat 74659, Int.negSucc 64993, Int.ofNat 45404, Int.negSucc 21584,
    Int.negSucc 93, Int.ofNat 15000, Int.negSucc 21166, Int.ofNat 19548, Int.negSucc 13201, Int.ofNat 5789, Int.negSucc 101, Int.negSucc 2762,
    Int.ofNat 3212, Int.negSucc 2364, Int.ofNat 1243, Int.negSucc 408, Int.negSucc 20, Int.ofNat 153, Int.negSucc 141, Int.ofNat 90,
    Int.negSucc 46, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc2_p9 : List (List Int) := [
  [
    Int.negSucc 46321, Int.ofNat 89106, Int.negSucc 86511, Int.ofNat 76796, Int.negSucc 67971, Int.ofNat 52040, Int.negSucc 37036, Int.ofNat 15419,
    Int.ofNat 4891, Int.negSucc 30269, Int.ofNat 53333, Int.negSucc 78442, Int.ofNat 99478, Int.negSucc 118215, Int.ofNat 130727, Int.negSucc 136427,
    Int.ofNat 134405, Int.negSucc 122980, Int.ofNat 104499, Int.negSucc 78001, Int.ofNat 48267, Int.negSucc 16210, Int.negSucc 12964, Int.ofNat 37051,
    Int.negSucc 52913, Int.ofNat 59132, Int.negSucc 56175, Int.ofNat 45189, Int.negSucc 29548, Int.ofNat 12502, Int.ofNat 2390, Int.negSucc 12572,
    Int.ofNat 17020, Int.negSucc 16204, Int.ofNat 11873, Int.negSucc 6279, Int.ofNat 1398, Int.ofNat 1651, Int.negSucc 2745, Int.ofNat 2464,
    Int.negSucc 1596, Int.ofNat 742, Int.negSucc 178, Int.negSucc 83, Int.ofNat 145, Int.negSucc 118, Int.ofNat 72, Int.negSucc 36,
    Int.ofNat 15, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49012, Int.ofNat 105266, Int.negSucc 98913, Int.ofNat 106508, Int.negSucc 101126, Int.ofNat 108020, Int.negSucc 103286, Int.ofNat 107897,
    Int.negSucc 103111, Int.ofNat 103498, Int.negSucc 97617, Int.ofNat 91946, Int.negSucc 83762, Int.ofNat 71130, Int.negSucc 59753, Int.ofNat 41194,
    Int.negSucc 26896, Int.ofNat 6037, Int.ofNat 8872, Int.negSucc 26303, Int.ofNat 37493, Int.negSucc 45859, Int.ofNat 48846, Int.negSucc 45869,
    Int.ofNat 39399, Int.negSucc 28290, Int.ofNat 16527, Int.negSucc 4575, Int.negSucc 5060, Int.ofNat 11282, Int.negSucc 13864, Int.ofNat 12969,
    Int.negSucc 9804, Int.ofNat 5670, Int.negSucc 1841, Int.negSucc 849, Int.ofNat 2139, Int.negSucc 2262, Int.ofNat 1712, Int.negSucc 981,
    Int.ofNat 385, Int.negSucc 32, Int.negSucc 110, Int.ofNat 127, Int.negSucc 94, Int.ofNat 55, Int.negSucc 27, Int.ofNat 12,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51515, Int.negSucc 106297, Int.ofNat 100986, Int.negSucc 101828, Int.ofNat 94531, Int.negSucc 92273, Int.ofNat 82885, Int.negSucc 76800,
    Int.ofNat 65356, Int.negSucc 55118, Int.ofNat 42150, Int.negSucc 28401, Int.ofNat 15204, Int.ofNat 38, Int.negSucc 11445, Int.ofNat 24924,
    Int.negSucc 32293, Int.ofNat 40472, Int.negSucc 42204, Int.ofNat 42902, Int.negSucc 38925, Int.ofNat 32760, Int.negSucc 24909, Int.ofNat 15414,
    Int.negSucc 6972, Int.negSucc 1117, Int.ofNat 6720, Int.negSucc 10164, Int.ofNat 11170, Int.negSucc 10007, Int.ofNat 7564, Int.negSucc 4501,
    Int.ofNat 1652, Int.ofNat 467, Int.negSucc 1634, Int.ofNat 1927, Int.negSucc 1629, Int.ofNat 1075, Int.negSucc 536, Int.ofNat 153,
    Int.ofNat 47, Int.negSucc 113, Int.ofNat 105, Int.negSucc 72, Int.ofNat 41, Int.negSucc 20, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17977, Int.ofNat 34191, Int.negSucc 34396, Int.ofNat 31066, Int.negSucc 29633, Int.ofNat 24701, Int.negSucc 21543, Int.ofNat 15121,
    Int.negSucc 10339, Int.ofNat 2939, Int.ofNat 2912, Int.negSucc 10199, Int.ofNat 15943, Int.negSucc 21499, Int.ofNat 25477, Int.negSucc 27652,
    Int.ofNat 28337, Int.negSucc 26320, Int.ofNat 23254, Int.negSucc 17855, Int.ofNat 12285, Int.negSucc 5893, Int.ofNat 365, Int.ofNat 4257,
    Int.negSucc 7383, Int.ofNat 8755, Int.negSucc 8767, Int.ofNat 7422, Int.negSucc 5453, Int.ofNat 3192, Int.negSucc 1132, Int.negSucc 398,
    Int.ofNat 1302, Int.negSucc 1593, Int.ofNat 1434, Int.negSucc 1038, Int.ofNat 598, Int.negSucc 242, Int.ofNat 20, Int.ofNat 80,
    Int.negSucc 100, Int.ofNat 81, Int.negSucc 53, Int.ofNat 29, Int.negSucc 14, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5068, Int.ofNat 13664, Int.negSucc 10336, Int.ofNat 13885, Int.negSucc 10922, Int.ofNat 14257, Int.negSucc 11830, Int.ofNat 14618,
    Int.negSucc 12862, Int.ofNat 14665, Int.negSucc 13594, Int.ofNat 13939, Int.negSucc 13343, Int.ofNat 11903, Int.negSucc 11333, Int.ofNat 8202,
    Int.negSucc 7160, Int.ofNat 3072, Int.negSucc 1399, Int.negSucc 2347, Int.ofNat 4163, Int.negSucc 6261, Int.ofNat 7282, Int.negSucc 7216,
    Int.ofNat 6826, Int.negSucc 5257, Int.ofNat 3815, Int.negSucc 2040, Int.ofNat 599, Int.ofNat 451, Int.negSucc 1111, Int.ofNat 1303,
    Int.negSucc 1206, Int.ofNat 920, Int.negSucc 580, Int.ofNat 281, Int.negSucc 70, Int.negSucc 44, Int.ofNat 85, Int.negSucc 81,
    Int.ofNat 60, Int.negSucc 37, Int.ofNat 20, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10091, Int.negSucc 22599, Int.ofNat 19725, Int.negSucc 21530, Int.ofNat 18329, Int.negSucc 19327, Int.ofNat 15951, Int.negSucc 15938,
    Int.ofNat 12598, Int.negSucc 11444, Int.ofNat 8428, Int.negSucc 6192, Int.ofNat 3812, Int.negSucc 848, Int.negSucc 666, Int.ofNat 3695,
    Int.negSucc 4300, Int.ofNat 6588, Int.negSucc 6435, Int.ofNat 7353, Int.negSucc 6684, Int.ofNat 6139, Int.negSucc 5165, Int.ofNat 3716,
    Int.negSucc 2638, Int.ofNat 1187, Int.negSucc 293, Int.negSucc 506, Int.ofNat 931, Int.negSucc 1040, Int.ofNat 984, Int.negSucc 761,
    Int.ofNat 508, Int.negSucc 272, Int.ofNat 93, Int.ofNat 15, Int.negSucc 65, Int.ofNat 74, Int.negSucc 61, Int.ofNat 42,
    Int.negSucc 25, Int.ofNat 13, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6668, Int.ofNat 13960, Int.negSucc 12917, Int.ofNat 13060, Int.negSucc 11638, Int.ofNat 11224, Int.negSucc 9474, Int.ofNat 8453,
    Int.negSucc 6482, Int.ofNat 4901, Int.negSucc 2917, Int.ofNat 985, Int.ofNat 701, Int.negSucc 2592, Int.ofNat 3649, Int.negSucc 5016,
    Int.ofNat 5235, Int.negSucc 5709, Int.ofNat 5151, Int.negSucc 4698, Int.ofNat 3707, Int.negSucc 2694, Int.ofNat 1722, Int.negSucc 719,
    Int.ofNat 79, Int.ofNat 492, Int.negSucc 730, Int.ofNat 818, Int.negSucc 759, Int.ofNat 590, Int.negSucc 410, Int.ofNat 230,
    Int.negSucc 91, Int.negSucc 0, Int.ofNat 48, Int.negSucc 63, Int.ofNat 57, Int.negSucc 43, Int.ofNat 28, Int.negSucc 16,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2702, Int.negSucc 4922, Int.ofNat 5226, Int.negSucc 4573, Int.ofNat 4673, Int.negSucc 3849, Int.ofNat 3711, Int.negSucc 2737,
    Int.ofNat 2344, Int.negSucc 1296, Int.ofNat 692, Int.ofNat 278, Int.negSucc 957, Int.ofNat 1641, Int.negSucc 2183, Int.ofNat 2396,
    Int.negSucc 2595, Int.ofNat 2299, Int.negSucc 2088, Int.ofNat 1465, Int.negSucc 993, Int.ofNat 376, Int.ofNat 68, Int.negSucc 403,
    Int.ofNat 609, Int.negSucc 625, Int.ofNat 590, Int.negSucc 450, Int.ofNat 315, Int.negSucc 181, Int.ofNat 71, Int.negSucc 3,
    Int.negSucc 38, Int.ofNat 52, Int.negSucc 51, Int.ofNat 41, Int.negSucc 29, Int.ofNat 18, Int.negSucc 10, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc2_M : List (List Int) := st_LHB_ccc2_p0 ++ st_LHB_ccc2_p1 ++ st_LHB_ccc2_p2 ++ st_LHB_ccc2_p3 ++ st_LHB_ccc2_p4 ++ st_LHB_ccc2_p5 ++ st_LHB_ccc2_p6 ++ st_LHB_ccc2_p7 ++ st_LHB_ccc2_p8 ++ st_LHB_ccc2_p9
def st_LHB_ccc2 : List (List Int) × Nat := (st_LHB_ccc2_M, 1612641269168503060)
private def c2_LHB_2_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 63690662894540218990, Int.ofNat 116058581480135997383, Int.negSucc 86100259008738848382, Int.ofNat 47933284251861040780, Int.negSucc 13945054680705237119, Int.negSucc 7121625644343343907, Int.ofNat 13723438570533718387, Int.negSucc 10634274246887551126,
    Int.ofNat 4613161240628096279, Int.negSucc 233716582412306761, Int.negSucc 1388296002195152497, Int.ofNat 1257709103939671121, Int.negSucc 647292259828842745, Int.ofNat 205994883118373017, Int.negSucc 24193667155655758, Int.negSucc 12432304712726340,
    Int.ofNat 6058309458697039, Int.ofNat 332960174353409, Int.negSucc 747808393283235, Int.negSucc 279069624914372, Int.ofNat 318833793785110, Int.ofNat 73808386213819, Int.negSucc 156881136756137, Int.ofNat 16257943982509,
    Int.ofNat 45431198431947, Int.negSucc 15820025513180, Int.negSucc 7110693829170, Int.negSucc 9408266922383, Int.ofNat 24702908636280, Int.negSucc 1015024594301, Int.negSucc 23428642752465, Int.ofNat 25443833856708,
    Int.ofNat 679442614864, Int.negSucc 25531638584857, Int.ofNat 13310422827788, Int.ofNat 3329350606469, Int.negSucc 14998989642108, Int.ofNat 16162526172186, Int.ofNat 13410059439853, Int.negSucc 20410937576274,
    Int.negSucc 11389091559721, Int.ofNat 14544236797929, Int.ofNat 8502037826623, Int.negSucc 7331460491805, Int.negSucc 5359944279290, Int.ofNat 2699141822719, Int.ofNat 2888630187083, Int.negSucc 595234726632,
    Int.negSucc 1332477774660, Int.negSucc 73906644198, Int.ofNat 490352607056, Int.ofNat 148640075869, Int.negSucc 110922162126, Int.negSucc 75242831835, Int.negSucc 4177470658, Int.ofNat 19848347547,
    Int.ofNat 11305023210, Int.negSucc 1199933414, Int.negSucc 2357710051, Int.negSucc 1015476128, Int.negSucc 123160846, Int.ofNat 212233781, Int.ofNat 80366205, Int.ofNat 32116566,
    Int.negSucc 2992681, Int.negSucc 3645558, Int.negSucc 2460076, Int.negSucc 826311, Int.negSucc 252220, Int.negSucc 57921, Int.negSucc 12157, Int.negSucc 2092,
    Int.negSucc 329, Int.negSucc 43, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 93374257032119673533, Int.negSucc 168112935901786638663, Int.ofNat 119262286573492868073, Int.negSucc 58314031034829823998, Int.ofNat 6208952198803030198, Int.ofNat 23156673770798481501, Int.negSucc 28609522952775831176, Int.ofNat 19400811412312356586,
    Int.negSucc 7272998450477810421, Int.negSucc 555131422213846634, Int.ofNat 3015158541963352337, Int.negSucc 2419366955349256236, Int.ofNat 1163196295204126282, Int.negSucc 339112612333130918, Int.ofNat 24378201457004979, Int.ofNat 28059974691104859,
    Int.negSucc 10866268100424960, Int.negSucc 1361710641306506, Int.ofNat 1524929014756507, Int.ofNat 606828636898640, Int.negSucc 627662226230469, Int.negSucc 125588500617165, Int.ofNat 216617798628434, Int.ofNat 56048408892698,
    Int.negSucc 139340088203752, Int.ofNat 4581817086105, Int.ofNat 87619797523849, Int.negSucc 60401482071308, Int.ofNat 4153587907696, Int.ofNat 33502045057749, Int.negSucc 24749570990202, Int.ofNat 22430516304158,
    Int.negSucc 12469566108138, Int.negSucc 30083277010624, Int.ofNat 36877036466595, Int.negSucc 7255356081300, Int.negSucc 37346276308316, Int.ofNat 40857972698292, Int.ofNat 31422142465141, Int.negSucc 45879614444595,
    Int.negSucc 25239763473180, Int.ofNat 32043779509007, Int.ofNat 18109027040263, Int.negSucc 16354631922340, Int.negSucc 11089492181626, Int.ofNat 6330690057976, Int.ofNat 5787637618631, Int.negSucc 1651476092163,
    Int.negSucc 2535926566109, Int.ofNat 8224681243, Int.ofNat 863312049914, Int.ofNat 299009008703, Int.negSucc 182104802572, Int.negSucc 178583617590, Int.negSucc 2350974732, Int.ofNat 45474074299,
    Int.ofNat 16900008936, Int.negSucc 27642474, Int.negSucc 5165624363, Int.negSucc 2257370207, Int.ofNat 47591627, Int.ofNat 260586119, Int.ofNat 231733407, Int.ofNat 37405093,
    Int.ofNat 1850720, Int.negSucc 9492213, Int.negSucc 4366545, Int.negSucc 1751041, Int.negSucc 476534, Int.negSucc 118010, Int.negSucc 23303, Int.negSucc 4190,
    Int.negSucc 632, Int.negSucc 86, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 11395613351788258091, Int.ofNat 14582574418095857582, Int.ofNat 5723684077754074503, Int.negSucc 27605790631426884531, Int.ofNat 40372697989505870854, Int.negSucc 39238038649813814567, Int.ofNat 27365805889086797543, Int.negSucc 12569462256002632864,
    Int.ofNat 1637197356505830662, Int.ofNat 3152481109678589039, Int.negSucc 3447724248287782491, Int.ofNat 2043969846220153914, Int.negSucc 772589759018114920, Int.ofNat 140925660633621683, Int.ofNat 35269776382307788, Int.negSucc 33597468915023711,
    Int.ofNat 6843250139957690, Int.ofNat 2924427991902319, Int.negSucc 1208886889069478, Int.negSucc 897005926466148, Int.ofNat 529138072705819, Int.ofNat 273330577703843, Int.negSucc 292017968808532, Int.negSucc 16029348732394,
    Int.ofNat 89246678337986, Int.negSucc 9279908787262, Int.negSucc 19713315177433, Int.negSucc 27355779184145, Int.ofNat 55513694758343, Int.negSucc 703953154751, Int.negSucc 49359311318570, Int.ofNat 50124565746624,
    Int.ofNat 1262740175153, Int.negSucc 48838087935666, Int.ofNat 26265959287224, Int.ofNat 4035049766938, Int.negSucc 28037970772336, Int.ofNat 34506639895265, Int.ofNat 24179901858948, Int.negSucc 42455862585305,
    Int.negSucc 20629772140473, Int.ofNat 30232749748400, Int.ofNat 15741089265552, Int.negSucc 15376248291330, Int.negSucc 10144674028317, Int.ofNat 5781774993611, Int.ofNat 5573443435002, Int.negSucc 1365042058497,
    Int.negSucc 2617523353862, Int.negSucc 83470095159, Int.ofNat 983434718410, Int.ofNat 279862815139, Int.negSucc 231602390352, Int.negSucc 147730601922, Int.negSucc 3578403815, Int.ofNat 39833731087,
    Int.ofNat 21736709429, Int.negSucc 2694705426, Int.negSucc 4798667862, Int.negSucc 1929980502, Int.negSucc 203313478, Int.ofNat 423831981, Int.ofNat 159343255, Int.ofNat 59581583,
    Int.negSucc 6333338, Int.negSucc 7498804, Int.negSucc 4771004, Int.negSucc 1602409, Int.negSucc 479009, Int.negSucc 109663, Int.negSucc 22658, Int.negSucc 3880,
    Int.negSucc 600, Int.negSucc 79, Int.negSucc 9, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 69572565085051637261, Int.ofNat 134966384984381270582, Int.negSucc 121944463096023016365, Int.ofNat 99807342012070938445, Int.negSucc 70778041165903512423, Int.ofNat 40347325871674164268, Int.negSucc 15194163503889601091, Int.negSucc 324821339423384323,
    Int.ofNat 6211855436403009689, Int.negSucc 5870019564981586916, Int.ofNat 3353737406823299297, Int.negSucc 1218336460252885843, Int.ofNat 165440488167922654, Int.ofNat 118380616823937136, Int.negSucc 96676722711324052, Int.ofNat 31107528932205871,
    Int.ofNat 1254956347060060, Int.negSucc 5041183642565623, Int.ofNat 601293464198103, Int.ofNat 1220120307500563, Int.negSucc 343582235740570, Int.negSucc 368610311823992, Int.ofNat 155415322137931, Int.ofNat 154323816957051,
    Int.negSucc 136880689684701, Int.negSucc 30853524374842, Int.ofNat 91026047689455, Int.negSucc 43503680072399, Int.ofNat 901263210776, Int.ofNat 21327017360769, Int.negSucc 17164693286424, Int.ofNat 28092526480019,
    Int.negSucc 21651169836277, Int.negSucc 30035446325394, Int.ofNat 41897199691060, Int.negSucc 9286327211833, Int.negSucc 36766985642837, Int.ofNat 42910266712099, Int.ofNat 27986372447961, Int.negSucc 47692525011794,
    Int.negSucc 21936528527122, Int.ofNat 33560785898370, Int.ofNat 16114227853693, Int.negSucc 17447288100239, Int.negSucc 10222114215188, Int.ofNat 6995073207358, Int.ofNat 5525357793528, Int.negSucc 1999731154303,
    Int.negSucc 2503260513858, Int.ofNat 164348308758, Int.ofNat 882382520236, Int.ofNat 244953574200, Int.negSucc 197015587456, Int.negSucc 168431661234, Int.ofNat 3292728490, Int.ofNat 46717862666,
    Int.ofNat 15495036831, Int.negSucc 1129402681, Int.negSucc 5042821867, Int.negSucc 2124679875, Int.ofNat 122274037, Int.ofNat 279057279, Int.ofNat 215497543, Int.ofNat 34167281,
    Int.negSucc 945698, Int.negSucc 9212417, Int.negSucc 4247676, Int.negSucc 1609075, Int.negSucc 436108, Int.negSucc 104347, Int.negSucc 20426, Int.negSucc 3564,
    Int.negSucc 530, Int.negSucc 71, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 102050358318263825488, Int.negSucc 191179167390420428344, Int.ofNat 155518165277887923611, Int.negSucc 105955596467584376267, Int.ofNat 54991613209218906790, Int.negSucc 14562967041162182929, Int.negSucc 8719555634895934650, Int.ofNat 15712665814103033223,
    Int.negSucc 12655012722443938006, Int.ofNat 6632103283211612130, Int.negSucc 2036480997602092534, Int.negSucc 73247302090020024, Int.ofNat 512151391578152015, Int.negSucc 335075976840105149, Int.ofNat 118923594756667503, Int.negSucc 12425010490045633,
    Int.negSucc 12032533894537327, Int.ofNat 5976442842545260, Int.ofNat 893847654927607, Int.negSucc 1617743799066986, Int.negSucc 14171216440490, Int.ofNat 572296874148749, Int.negSucc 148889283741304, Int.negSucc 148562122020399,
    Int.ofNat 56205616261335, Int.ofNat 58262110912933, Int.negSucc 25760968927159, Int.negSucc 54819215552643, Int.ofNat 68979398589624, Int.ofNat 5362907919273, Int.negSucc 54347837176401, Int.ofNat 45516624773805,
    Int.ofNat 85764375044, Int.negSucc 40425412644489, Int.ofNat 25241961185019, Int.negSucc 4475712570961, Int.negSucc 21971206831590, Int.ofNat 40866002773200, Int.ofNat 16053206892546, Int.negSucc 46912215553997,
    Int.negSucc 13990460687172, Int.ofNat 33315106454873, Int.ofNat 11792048117975, Int.negSucc 17335478894115, Int.negSucc 8309154983042, Int.ofNat 6866458633078, Int.ofNat 4898200771002, Int.negSucc 1874349549940,
    Int.negSucc 2443150034955, Int.ofNat 110274240768, Int.ofNat 978079327529, Int.ofNat 225435317495, Int.negSucc 256713420060, Int.negSucc 138462610159, Int.ofNat 10188308306, Int.ofNat 39937658114,
    Int.ofNat 18964583358, Int.negSucc 3499731395, Int.negSucc 4976925252, Int.negSucc 1634607477, Int.negSucc 78516537, Int.ofNat 417419030, Int.ofNat 153904757, Int.ofNat 46447180,
    Int.negSucc 7296281, Int.negSucc 7957763, Int.negSucc 4339724, Int.negSucc 1452758, Int.negSucc 408969, Int.negSucc 92614, Int.negSucc 18264, Int.negSucc 3075,
    Int.negSucc 454, Int.negSucc 59, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 73340785773358821270, Int.ofNat 132216704147859435992, Int.negSucc 93839059961377067419, Int.ofNat 44723842353859738108, Int.negSucc 886177672787193775, Int.negSucc 25805363516286744277, Int.ofNat 32563509662448295033, Int.negSucc 25301984774836878298,
    Int.ofNat 13442414377156089526, Int.negSucc 4085594786842409275, Int.negSucc 479844515567466522, Int.ofNat 1477659607020058046, Int.negSucc 1005609764061409253, Int.ofNat 402815069231055047, Int.negSucc 77565637088052692, Int.negSucc 20659415168722601,
    Int.ofNat 21362605476143294, Int.negSucc 4368223082526167, Int.negSucc 2915236930239473, Int.ofNat 1602445245537306, Int.ofNat 588364159777217, Int.negSucc 652128761637805, Int.negSucc 104005486714915, Int.ofNat 306025393565400,
    Int.negSucc 76182690857929, Int.negSucc 96556322122805, Int.ofNat 74354203603681, Int.negSucc 5171641162175, Int.ofNat 2813131244707, Int.negSucc 7249088258928, Int.negSucc 5032847344886, Int.ofNat 41190630506306,
    Int.negSucc 37535635683114, Int.negSucc 30785160310372, Int.ofNat 49428454810758, Int.negSucc 12015399466814, Int.negSucc 33636478345563, Int.ofNat 45189519639630, Int.ofNat 19794733859527, Int.negSucc 49648073064865,
    Int.negSucc 14484759183806, Int.ofNat 35478772040369, Int.ofNat 11604481507408, Int.negSucc 19050352837986, Int.negSucc 8196396663846, Int.ofNat 8077761185395, Int.ofNat 4859434161041, Int.negSucc 2613061761681,
    Int.negSucc 2380732210271, Int.ofNat 457898521414, Int.ofNat 902478229408, Int.ofNat 135993621779, Int.negSucc 222794175232, Int.negSucc 144961440286, Int.ofNat 14013060611, Int.ofNat 47855499128,
    Int.ofNat 12679993648, Int.negSucc 3145135666, Int.negSucc 4738097835, Int.negSucc 1829845520, Int.ofNat 248603877, Int.ofNat 307577665, Int.ofNat 183119278, Int.ofNat 27636736,
    Int.negSucc 5588756, Int.negSucc 8627630, Int.negSucc 3955747, Int.negSucc 1351608, Int.negSucc 361881, Int.negSucc 81035, Int.negSucc 15544, Int.negSucc 2554,
    Int.negSucc 369, Int.negSucc 46, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 13406524183805433434, Int.negSucc 17122071117774325128, Int.negSucc 7230466854503040875, Int.ofNat 34507115699137554535, Int.negSucc 52149587019300490432, Int.ofNat 53502645842612407321, Int.negSucc 40836033632151356719, Int.ofNat 22613694538888349611,
    Int.negSucc 7378490121285448987, Int.negSucc 894316848462654385, Int.ofNat 3123448385515664031, Int.negSucc 2360942853310502345, Int.ofNat 1080322206225461142, Int.negSucc 281927246833708766, Int.negSucc 12537062820067238, Int.ofNat 52722004906320267,
    Int.negSucc 22580713491436107, Int.negSucc 984041822782537, Int.ofNat 5134903051784301, Int.negSucc 1037039793630262, Int.negSucc 1293983713128452, Int.ofNat 638749986778979, Int.ofNat 273547340689352, Int.negSucc 266254069274409,
    Int.negSucc 79284782370821, Int.ofNat 150257773109063, Int.negSucc 1048197673422, Int.negSucc 98522563040774, Int.ofNat 73070447978379, Int.ofNat 19557717717052, Int.negSucc 52776367679438, Int.ofNat 31395426380581,
    Int.negSucc 5582296564211, Int.negSucc 21577118859719, Int.ofNat 24195049161848, Int.negSucc 20033186115630, Int.negSucc 11789084665776, Int.ofNat 50334331316019, Int.ofNat 2340629396544, Int.negSucc 52541487013724,
    Int.negSucc 2656154114037, Int.ofNat 37101583009526, Int.ofNat 4894020528138, Int.negSucc 19897736908242, Int.negSucc 4985452154342, Int.ofNat 8405038481962, Int.ofNat 3599616528891, Int.negSucc 2653892360557,
    Int.negSucc 2057769316235, Int.ofNat 428212818428, Int.ofNat 926264695005, Int.ofNat 129375413630, Int.negSucc 284346835272, Int.negSucc 120016819783, Int.ofNat 30803206578, Int.ofNat 39133302076,
    Int.ofNat 13988269803, Int.negSucc 4577561125, Int.negSucc 5049112859, Int.negSucc 1173247995, Int.ofNat 111497267, Int.ofNat 393888093, Int.ofNat 141241714, Int.ofNat 27329291,
    Int.negSucc 8603239, Int.negSucc 8255354, Int.negSucc 3674514, Int.negSucc 1212383, Int.negSucc 311081, Int.negSucc 68823, Int.negSucc 12581, Int.negSucc 2050,
    Int.negSucc 280, Int.negSucc 35, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 32921501827804216686, Int.negSucc 68774952338221720958, Int.ofNat 74626002442206080119, Int.negSucc 76612973812603076803, Int.ofNat 68967994436666713438, Int.negSucc 51272251789864156284, Int.ofNat 28978463632992227093, Int.negSucc 9671810151780404386,
    Int.negSucc 1795423193937293479, Int.ofNat 5421329120022253566, Int.negSucc 4441110344533729732, Int.ofNat 2273996590148977534, Int.negSucc 719302987526923126, Int.ofNat 46755694961176170, Int.ofNat 100226936530188668, Int.negSucc 64112602861275045,
    Int.ofNat 12487187650608704, Int.ofNat 8292140769684677, Int.negSucc 5850087465078401, Int.negSucc 609195759600602, Int.ofNat 2003788278173392, Int.negSucc 327951455660603, Int.negSucc 640188100761977, Int.ofNat 321172398297963,
    Int.ofNat 113693375854705, Int.negSucc 142559837489805, Int.negSucc 3278707234914, Int.ofNat 47148974108425, Int.ofNat 27945373888730, Int.negSucc 52902919572677, Int.ofNat 2616444348338, Int.ofNat 61774646462553,
    Int.negSucc 52452292867260, Int.negSucc 32775945547933, Int.ofNat 53001442498130, Int.negSucc 13147887905535, Int.negSucc 23779925554507, Int.ofNat 44170727509152, Int.ofNat 4573598220629, Int.negSucc 48431505624302,
    Int.negSucc 1618843992348, Int.ofNat 35526641467670, Int.ofNat 3809372455869, Int.negSucc 19938323229961, Int.negSucc 4551193041979, Int.ofNat 9035154760559, Int.ofNat 3545500844761, Int.negSucc 3292292704279,
    Int.negSucc 2060725900131, Int.ofNat 834267695538, Int.ofNat 886703233289, Int.negSucc 22365500443, Int.negSucc 250344719293, Int.negSucc 103911396013, Int.ofNat 28311469943, Int.ofNat 46422821980,
    Int.ofNat 8549546816, Int.negSucc 5627552333, Int.negSucc 4164335185, Int.negSucc 1340847753, Int.ofNat 383917495, Int.ofNat 330227827, Int.ofNat 136335945, Int.ofNat 18123724,
    Int.negSucc 10440392, Int.negSucc 7698760, Int.negSucc 3433004, Int.negSucc 1026020, Int.negSucc 267310, Int.negSucc 54466, Int.negSucc 10065, Int.negSucc 1512,
    Int.negSucc 208, Int.negSucc 24, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_2_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 42778833949281066202, Int.ofNat 83915999550518467076, Int.negSucc 77974648113331912638, Int.ofNat 65890710242832975700, Int.negSucc 47577902403932990624, Int.ofNat 26299838217459774889, Int.negSucc 7524524838353667674, Int.negSucc 4288391092897642289,
    Int.ofNat 8259979604516214473, Int.negSucc 6918552385412419997, Int.ofNat 3833535188159382436, Int.negSucc 1379204567384563798, Int.ofNat 175444668931104763, Int.ofNat 158127746453804914, Int.negSucc 134165359572556067, Int.ofNat 46032776305973775,
    Int.ofNat 5713936546733717, Int.negSucc 14122059687310723, Int.ofNat 4098882359483180, Int.ofNat 2789683954741886, Int.negSucc 2177962664846315, Int.negSucc 319434736455077, Int.ofNat 840092252527395, Int.negSucc 95884065414250,
    Int.negSucc 336964960516156, Int.ofNat 174477538826865, Int.ofNat 87114282858892, Int.negSucc 127865923598481, Int.ofNat 40437714417939, Int.ofNat 36526531285551, Int.negSucc 27872023652680, Int.ofNat 4212070355024,
    Int.negSucc 22580247576484, Int.ofNat 10489927334006, Int.ofNat 25467476911524, Int.negSucc 41591315207173, Int.ofNat 865098945271, Int.ofNat 59393035892786, Int.negSucc 15469733825515, Int.negSucc 55668912281384,
    Int.ofNat 12474943865805, Int.ofNat 39033630772387, Int.negSucc 4661258924366, Int.negSucc 21713996455690, Int.negSucc 146526210864, Int.ofNat 9840953673689, Int.ofNat 1567588237967, Int.negSucc 3530762336783,
    Int.negSucc 1368962936928, Int.ofNat 837549830500, Int.ofNat 775094639286, Int.negSucc 9313332226, Int.negSucc 293321836050, Int.negSucc 89274416449, Int.ofNat 53512655640, Int.ofNat 36162887063,
    Int.ofNat 6780193232, Int.negSucc 5549494797, Int.negSucc 4738130643, Int.negSucc 608193694, Int.ofNat 329588400, Int.ofNat 341206288, Int.ofNat 118192356, Int.ofNat 6311582,
    Int.negSucc 9759464, Int.negSucc 7942644, Int.negSucc 2854882, Int.negSucc 908974, Int.negSucc 207266, Int.negSucc 43936, Int.negSucc 7239, Int.negSucc 1115,
    Int.negSucc 137, Int.negSucc 16, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 25812642146732492513, Int.negSucc 48867852219856654767, Int.ofNat 40742317393306173155, Int.negSucc 28122347239180465292, Int.ofNat 13327930798317892583, Int.ofNat 39198488921873845, Int.negSucc 8614947488257835821, Int.ofNat 11147021054898704070,
    Int.negSucc 9072969919966088397, Int.ofNat 5255328806884229639, Int.negSucc 2054183628876343175, Int.ofNat 329351892312706312, Int.ofNat 224953337552309105, Int.negSucc 229400122340974180, Int.ofNat 102279196263735528, Int.negSucc 8591696141186667,
    Int.negSucc 22492778772173754, Int.ofNat 14103150494249482, Int.ofNat 674692871820598, Int.negSucc 4928990600575631, Int.ofNat 1573037110034622, Int.ofNat 1168263552466366, Int.negSucc 938246687003708, Int.negSucc 113120477635754,
    Int.ofNat 356826096643516, Int.negSucc 42184375534098, Int.negSucc 152319583622564, Int.ofNat 67872163213291, Int.ofNat 91978847873087, Int.negSucc 96311775205933, Int.negSucc 9046724750531, Int.ofNat 79835859307212,
    Int.negSucc 51416930581614, Int.negSucc 32565660451222, Int.ofNat 41406578365624, Int.negSucc 11078604814339, Int.negSucc 1634918821451, Int.ofNat 35736553951675, Int.negSucc 19488957830160, Int.negSucc 39807991999104,
    Int.ofNat 17151852278702, Int.ofNat 30627361353046, Int.negSucc 7576263168732, Int.negSucc 18343710160782, Int.ofNat 1015231448805, Int.ofNat 9021621643498, Int.ofNat 1353395899091, Int.negSucc 3693429558764,
    Int.negSucc 1414653698095, Int.ofNat 1179646866863, Int.ofNat 782641936199, Int.negSucc 205991185833, Int.negSucc 264618278734, Int.negSucc 44211392543, Int.ofNat 43212040134, Int.ofNat 39590260621,
    Int.ofNat 3477021912, Int.negSucc 7812604747, Int.negSucc 3265111584, Int.negSucc 670325995, Int.ofNat 475343918, Int.ofNat 327367768, Int.ofNat 80567932, Int.ofNat 6883902,
    Int.negSucc 13709526, Int.negSucc 6408616, Int.negSucc 2686888, Int.negSucc 690284, Int.negSucc 170909, Int.negSucc 30894, Int.negSucc 5363, Int.negSucc 713,
    Int.negSucc 90, Int.negSucc 9, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 5006484205019880592, Int.ofNat 8260368927176820550, Int.negSucc 3451950737950278112, Int.negSucc 3055464991953086353, Int.ofNat 9181999510268576654, Int.negSucc 12822640042666659918, Int.ofNat 12895656364107458907, Int.negSucc 9977035616290086563,
    Int.ofNat 5871519889576485857, Int.negSucc 2396690739341104074, Int.ofNat 398175030549971893, Int.ofNat 309507042241578251, Int.negSucc 337661151953812796, Int.ofNat 173205747416619759, Int.negSucc 34544799951598845, Int.negSucc 27392442249052224,
    Int.ofNat 28560441369601801, Int.negSucc 6970167227805543, Int.negSucc 6422520502631533, Int.ofNat 5269769701602903, Int.ofNat 213224037894515, Int.negSucc 2005480865951920, Int.ofNat 626833311326607, Int.ofNat 543249129874572,
    Int.negSucc 471685504192285, Int.negSucc 10814007090260, Int.ofNat 197084434265637, Int.negSucc 70209544708167, Int.negSucc 41134766709418, Int.ofNat 28610425100512, Int.ofNat 34966982733447, Int.negSucc 26322033643746,
    Int.negSucc 57367803572488, Int.ofNat 48599919839976, Int.ofNat 32659454531694, Int.negSucc 60878644516499, Int.ofNat 11360149027767, Int.ofNat 59911419734517, Int.negSucc 32482943478067, Int.negSucc 49881635010995,
    Int.ofNat 27886030967201, Int.ofNat 34975970057606, Int.negSucc 15060006769642, Int.negSucc 20575631032546, Int.ofNat 5526548592634, Int.ofNat 10196274471744, Int.negSucc 1039274731491, Int.negSucc 4155930890727,
    Int.negSucc 362765359229, Int.ofNat 1246892279103, Int.ofNat 483467483056, Int.negSucc 177678185595, Int.negSucc 258700770006, Int.negSucc 45084898589, Int.ofNat 70391301306, Int.ofNat 29823131712,
    Int.negSucc 1826126982, Int.negSucc 5961803824, Int.negSucc 3809562946, Int.negSucc 43485140, Int.ofNat 515207603, Int.ofNat 255090410, Int.ofNat 84458730, Int.negSucc 11630141,
    Int.negSucc 10126343, Int.negSucc 6793427, Int.negSucc 1988589, Int.negSucc 592575, Int.negSucc 117650, Int.negSucc 23223, Int.negSucc 3348, Int.negSucc 471,
    Int.negSucc 49, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5707703824671731794, Int.ofNat 11895237595198810589, Int.negSucc 13035446614585191443, Int.ofNat 14043281319105982714, Int.negSucc 13968611049141323722, Int.ofNat 12223116568972684162, Int.negSucc 9007757154392804286, Int.ofNat 5274282624933044894,
    Int.negSucc 2153228247235983290, Int.ofNat 282744591860281290, Int.ofNat 417212556816799265, Int.negSucc 437641742414564222, Int.ofNat 240614961745227718, Int.negSucc 63486835479499420, Int.negSucc 28777983123228245, Int.ofNat 44565646030234856,
    Int.negSucc 19951546200216669, Int.negSucc 4782436520703455, Int.ofNat 10217327815318201, Int.negSucc 3189079302620924, Int.negSucc 2380635743644562, Int.ofNat 2114282616793988, Int.ofNat 83419422982280, Int.negSucc 827172138208490,
    Int.ofNat 261246403244649, Int.ofNat 274439325619366, Int.negSucc 253555065945381, Int.negSucc 14451762297777, Int.ofNat 165463763305505, Int.negSucc 87398611680116, Int.negSucc 45054930139383, Int.ofNat 66671760208759,
    Int.negSucc 18975333015189, Int.negSucc 18163898086769, Int.ofNat 3850843015273, Int.negSucc 8323399449008, Int.ofNat 35181474898533, Int.ofNat 18323404444165, Int.negSucc 50162063172526, Int.negSucc 21052059019009,
    Int.ofNat 39163677241602, Int.ofNat 18337916246248, Int.negSucc 21054567325892, Int.negSucc 12617329864732, Int.ofNat 8010647894884, Int.ofNat 7121439935153, Int.negSucc 1683103492433, Int.negSucc 3381086402323,
    Int.negSucc 370524895103, Int.ofNat 1319017200699, Int.ofNat 539161501764, Int.negSucc 361977950172, Int.negSucc 246301565867, Int.ofNat 26366171396, Int.ofNat 54007497405, Int.ofNat 25706891301,
    Int.negSucc 1717679548, Int.negSucc 8729328414, Int.negSucc 2086097633, Int.ofNat 78459011, Int.ofNat 477489400, Int.ofNat 284033719, Int.ofNat 25627414, Int.negSucc 3660968,
    Int.negSucc 14172901, Int.negSucc 4824042, Int.negSucc 1826574, Int.negSucc 399099, Int.negSucc 90849, Int.negSucc 14190, Int.negSucc 2229, Int.negSucc 252,
    Int.negSucc 28, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6531574444687195029, Int.negSucc 12894029421974031411, Int.ofNat 12292822977299538173, Int.negSucc 11051900543807499177, Int.ofNat 9041903243222356783, Int.negSucc 6415926438411035532, Int.ofNat 3659204781728008867, Int.negSucc 1384708812738271029,
    Int.negSucc 7640846195159355, Int.ofNat 529803022060040383, Int.negSucc 502106752848571069, Int.ofNat 281800969387674171, Int.negSucc 81393840330385478, Int.negSucc 31528167937281615, Int.ofNat 60172813087205176, Int.negSucc 35625490089344100,
    Int.ofNat 495676583892242, Int.ofNat 14690703983401420, Int.negSucc 8782948836036560, Int.negSucc 1283502745973841, Int.ofNat 4075051287822978, Int.negSucc 1366207289307592, Int.negSucc 956600394004442, Int.ofNat 920224895815934,
    Int.negSucc 33073755241301, Int.negSucc 333785235610088, Int.ofNat 144425574528189, Int.ofNat 118938571256055, Int.negSucc 114119055867190, Int.negSucc 43796137609885, Int.ofNat 116123599254571, Int.negSucc 29869480069909,
    Int.negSucc 100550973582439, Int.ofNat 67051473696832, Int.ofNat 44708687071600, Int.negSucc 58368883222865, Int.ofNat 13623539334927, Int.ofNat 38981047906751, Int.negSucc 40247813248009, Int.negSucc 27221422991681,
    Int.ofNat 36784159724314, Int.ofNat 20213384080465, Int.negSucc 22329973163509, Int.negSucc 13881974563251, Int.ofNat 10208686399674, Int.ofNat 8198291145313, Int.negSucc 3550604998921, Int.negSucc 4003603248906,
    Int.ofNat 781161082877, Int.ofNat 1485732809410, Int.ofNat 67086397635, Int.negSucc 337477128886, Int.negSucc 164450770529, Int.ofNat 8215601643, Int.ofNat 71934009064, Int.ofNat 19730883249,
    Int.negSucc 9761765815, Int.negSucc 5435815958, Int.negSucc 2247916255, Int.ofNat 388848146, Int.ofNat 598963394, Int.ofNat 145980463, Int.ofNat 44998906, Int.negSucc 22178436,
    Int.negSucc 9200881, Int.negSucc 4971913, Int.negSucc 1198798, Int.negSucc 321564, Int.negSucc 54429, Int.negSucc 9606, Int.negSucc 1166, Int.negSucc 142,
    Int.negSucc 12, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3547252797853530971, Int.ofNat 6835009434959309473, Int.negSucc 6066164002216687578, Int.ofNat 4841849908105501918, Int.negSucc 3312010814889843384, Int.ofNat 1743094754328794069, Int.negSucc 451723956455096605, Int.negSucc 335716191680624488,
    Int.ofNat 597591678741963464, Int.negSucc 501932363537143915, Int.ofNat 274705337466420638, Int.negSucc 73272768467869486, Int.negSucc 43296492867681034, Int.ofNat 75588391085488021, Int.negSucc 50119908510565803, Int.ofNat 6962800182996572,
    Int.ofNat 18152574675262180, Int.negSucc 15792330690953108, Int.ofNat 1926027520886943, Int.ofNat 5531265040774049, Int.negSucc 3644539987032507, Int.negSucc 466463350206912, Int.ofNat 1680901803612469, Int.negSucc 604838508213133,
    Int.negSucc 397616056967155, Int.ofNat 483789617943317, Int.negSucc 85646259666070, Int.negSucc 172892170952040, Int.ofNat 136840205710399, Int.ofNat 15627522828007, Int.negSucc 68819871096892, Int.negSucc 12231550643762,
    Int.ofNat 37070831245147, Int.ofNat 27525073777803, Int.negSucc 53258967571057, Int.negSucc 13427463649617, Int.ofNat 75474116358505, Int.negSucc 2739817357495, Int.negSucc 75407371200252, Int.ofNat 4869089289407,
    Int.ofNat 55529354599250, Int.negSucc 330380050187, Int.negSucc 31708222919600, Int.negSucc 2714364786836, Int.ofNat 14338309001713, Int.ofNat 2990349882585, Int.negSucc 4903292583691, Int.negSucc 2055993936980,
    Int.ofNat 951432095880, Int.ofNat 1076378569588, Int.ofNat 145308973054, Int.negSucc 415210651244, Int.negSucc 179446820871, Int.ofNat 87708930927, Int.ofNat 55114898165, Int.ofNat 6357378982,
    Int.negSucc 5773635124, Int.negSucc 7606266045, Int.negSucc 823632125, Int.ofNat 707910567, Int.ofNat 375374729, Int.ofNat 201009925, Int.negSucc 16574255, Int.negSucc 10614267,
    Int.negSucc 11785019, Int.negSucc 3145704, Int.negSucc 1029942, Int.negSucc 189005, Int.negSucc 37826, Int.negSucc 4930, Int.negSucc 662, Int.negSucc 59,
    Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1027889614893497566, Int.negSucc 1910603985692659972, Int.ofNat 1503132506870308713, Int.negSucc 917793283564743904, Int.ofNat 288588760592673999, Int.ofNat 230961964562580128, Int.negSucc 523488309831607194, Int.ofNat 561735287533111284,
    Int.negSucc 416885300074336913, Int.ofNat 207865116230229098, Int.negSucc 32278358340811075, Int.negSucc 66584694284237104, Int.ofNat 88970591213564229, Int.negSucc 58164519995106717, Int.ofNat 9669823024002191, Int.ofNat 21935106628904150,
    Int.negSucc 22926800381280034, Int.ofNat 6333742872446948, Int.ofNat 6331355137342048, Int.negSucc 6664370444548678, Int.ofNat 1095058158690685, Int.ofNat 2129206133356548, Int.negSucc 1498923600804100, Int.negSucc 125606865558562,
    Int.ofNat 686067134991507, Int.negSucc 290332736346856, Int.negSucc 185544122866792, Int.ofNat 287409334759259, Int.negSucc 55167144150822, Int.negSucc 158773026220170, Int.ofNat 131994080356579, Int.ofNat 19970912446529,
    Int.negSucc 105887036801024, Int.ofNat 31460655885822, Int.ofNat 44378513831444, Int.negSucc 11541203310528, Int.ofNat 7233017055941, Int.negSucc 13061830406044, Int.negSucc 31363096978866, Int.ofNat 15587322645764,
    Int.ofNat 31643240042647, Int.negSucc 6766650038464, Int.negSucc 21400715936325, Int.negSucc 469202383161, Int.ofNat 11216228205712, Int.ofNat 2979722807209, Int.negSucc 4784103990498, Int.negSucc 2570917577785,
    Int.ofNat 1630785586340, Int.ofNat 1337748067925, Int.negSucc 357812241911, Int.negSucc 423332466340, Int.negSucc 22776781174, Int.ofNat 57893533470, Int.ofNat 52081170719, Int.ofNat 7242341209,
    Int.negSucc 14140180269, Int.negSucc 3893046974, Int.negSucc 398833871, Int.ofNat 574680862, Int.ofNat 538275507, Int.ofNat 39153517, Int.ofNat 9579824, Int.negSucc 23624317,
    Int.negSucc 6997644, Int.negSucc 2979574, Int.negSucc 593193, Int.negSucc 136469, Int.negSucc 19090, Int.negSucc 2835, Int.negSucc 272, Int.negSucc 26,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27508878032727261, Int.negSucc 98017723187865924, Int.ofNat 210649573049067062, Int.negSucc 348363334218050144, Int.ofNat 452870386887180978, Int.negSucc 475336399674272905, Int.ofNat 400280550512010230, Int.negSucc 254898467848610366,
    Int.ofNat 94005303643457784, Int.ofNat 30501990147819999, Int.negSucc 92406258729909344, Int.ofNat 93541284231897196, Int.negSucc 54274546996860250, Int.ofNat 4425319254232523, Int.ofNat 27382175019084725, Int.negSucc 28576433391871516,
    Int.ofNat 9882424963293567, Int.ofNat 6926616709814799, Int.negSucc 9804307062169915, Int.ofNat 3259960909096052, Int.ofNat 2331998540940128, Int.negSucc 2771611292141628, Int.ofNat 610375152239339, Int.ofNat 781543110116953,
    Int.negSucc 675396553364422, Int.ofNat 67115866669626, Int.ofNat 274552268492273, Int.negSucc 170048406112385, Int.negSucc 80343816339214, Int.ofNat 142311219918415, Int.negSucc 6462012254258, Int.negSucc 136185760233091,
    Int.ofNat 62701445858988, Int.ofNat 98571215034042, Int.negSucc 86354039538969, Int.negSucc 32037584832748, Int.ofNat 84793592778400, Int.negSucc 15278548807596, Int.negSucc 70580398639395, Int.ofNat 26581773521623,
    Int.ofNat 50727693722453, Int.negSucc 18289620807131, Int.negSucc 31069530194647, Int.ofNat 8101061758335, Int.ofNat 16062368420416, Int.negSucc 2255619600821, Int.negSucc 6796222540152, Int.ofNat 53448898439,
    Int.ofNat 2106358733344, Int.ofNat 418190966221, Int.negSucc 316097960677, Int.negSucc 307228600379, Int.negSucc 66247252855, Int.ofNat 112325525643, Int.ofNat 42819838226, Int.negSucc 12499218329,
    Int.negSucc 7370123582, Int.negSucc 4490785345, Int.ofNat 202906817, Int.ofNat 1004191799, Int.ofNat 200800652, Int.ofNat 100725018, Int.negSucc 37302881, Int.negSucc 12203166,
    Int.negSucc 7749289, Int.negSucc 1674540, Int.negSucc 451804, Int.negSucc 67877, Int.negSucc 11203, Int.negSucc 1146, Int.negSucc 119, Int.negSucc 7,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 164053785948185694, Int.ofNat 328124846275392537, Int.negSucc 323176392805465254, Int.ofNat 301241398692331959, Int.negSucc 250730146595438295, Int.ofNat 169705259061969602, Int.negSucc 70982798827463089, Int.negSucc 21163125306377907,
    Int.ofNat 82462962649845946, Int.negSucc 100424210281183499, Int.ofNat 78911354721236358, Int.negSucc 34640225898943382, Int.negSucc 9750785814251532, Int.ofNat 34198364589288252, Int.negSucc 31170324521757148, Int.ofNat 10557533193017075,
    Int.ofNat 8170291380253416, Int.negSucc 12540009861575586, Int.ofNat 5414913835263179, Int.ofNat 2244250999092107, Int.negSucc 3990913354633696, Int.ofNat 1516842785165318, Int.ofNat 823325843761796, Int.negSucc 1171443602337227,
    Int.ofNat 398336289080229, Int.ofNat 281070406828804, Int.negSucc 402818860261009, Int.ofNat 137030879771596, Int.ofNat 133351996604512, Int.negSucc 160794489381077, Int.negSucc 1439794477954, Int.ofNat 79865793221764,
    Int.negSucc 9471455509086, Int.negSucc 52659291677847, Int.negSucc 431266183620, Int.ofNat 71510936701071, Int.ofNat 4812885751621, Int.negSucc 81272648824518, Int.negSucc 8763644620221, Int.ofNat 64644173261479,
    Int.ofNat 11231302065569, Int.negSucc 37547092462014, Int.negSucc 10036605314458, Int.ofNat 16113758320213, Int.ofNat 6745103462652, Int.negSucc 4524124907601, Int.negSucc 3656679012662, Int.ofNat 124636711790,
    Int.ofNat 1656036583850, Int.ofNat 677342224931, Int.negSucc 586420508401, Int.negSucc 367528785543, Int.ofNat 113423728000, Int.ofNat 84564237470, Int.ofNat 15197315788, Int.negSucc 4154096966,
    Int.negSucc 12840568929, Int.negSucc 1748773471, Int.ofNat 1091870223, Int.ofNat 484310195, Int.ofNat 355894185, Int.negSucc 35687810, Int.negSucc 11997401, Int.negSucc 17950491,
    Int.negSucc 4207754, Int.negSucc 1373544, Int.negSucc 221831, Int.negSucc 40985, Int.negSucc 4464, Int.negSucc 502, Int.negSucc 34, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40023747127029639, Int.negSucc 74071072839938654, Int.ofNat 56029891057536563, Int.negSucc 26505490040441623, Int.negSucc 11245028450526400, Int.ofNat 49809746386975225, Int.negSucc 78663541942572563, Int.ofNat 88103443412953020,
    Int.negSucc 74321963158433818, Int.ofNat 42109182435510066, Int.negSucc 3508186624440504, Int.negSucc 26895222775269875, Int.ofNat 37999540748674876, Int.negSucc 28009723007421354, Int.ofNat 6513846080410739, Int.ofNat 11054071347555785,
    Int.negSucc 14690637454769060, Int.ofNat 6832389054347758, Int.ofNat 2223203874424972, Int.negSucc 5121859681108222, Int.ofNat 2577572531560364, Int.ofNat 590244386093044, Int.negSucc 1528088244868518, Int.ofNat 730613485676518,
    Int.ofNat 224449157028520, Int.negSucc 517101437818327, Int.ofNat 269943475928000, Int.ofNat 133898914766871, Int.negSucc 293505689636130, Int.ofNat 100983883382337, Int.ofNat 133380765317850, Int.negSucc 169249990167802,
    Int.negSucc 1411910106499, Int.ofNat 124112569354122, Int.negSucc 33239239397240, Int.negSucc 44083512405995, Int.ofNat 21583322705416, Int.negSucc 12095754609947, Int.negSucc 12479048680382, Int.ofNat 29787163591147,
    Int.ofNat 12003355751983, Int.negSucc 24258338390896, Int.negSucc 11916878454266, Int.ofNat 13497999422909, Int.ofNat 9264457847543, Int.negSucc 5792895786639, Int.negSucc 5502866941481, Int.ofNat 1931347863537,
    Int.ofNat 2383240708173, Int.negSucc 391528992511, Int.negSucc 645863316398, Int.negSucc 61164400229, Int.ofNat 58308760190, Int.ofNat 82958411598, Int.ofNat 19411876472, Int.negSucc 22544662071,
    Int.negSucc 5937439186, Int.negSucc 619727423, Int.ofNat 693101039, Int.ofNat 882001806, Int.ofNat 25040290, Int.ofNat 18392471, Int.negSucc 36362108, Int.negSucc 9207559,
    Int.negSucc 3832790, Int.negSucc 666332, Int.negSucc 139125, Int.negSucc 16143, Int.negSucc 1969, Int.negSucc 138, Int.negSucc 9, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26364624504612082, Int.negSucc 54170975246351599, Int.ofNat 57907677508584181, Int.negSucc 62034731483519550, Int.ofNat 63543309051786066, Int.negSucc 58905492266719094, Int.ofNat 45671423784184313, Int.negSucc 24188630814493729,
    Int.negSucc 1311392075269581, Int.ofNat 23676803951430415, Int.negSucc 35518670190276201, Int.ofNat 32815097897656279, Int.negSucc 17648385797724334, Int.negSucc 1677022736853153, Int.ofNat 14593420663025470, Int.negSucc 15177735886615421,
    Int.ofNat 6340014604776393, Int.ofNat 3031775485105515, Int.negSucc 6246628452897943, Int.ofNat 3536136219821851, Int.ofNat 358850154782117, Int.negSucc 1925408416868759, Int.ofNat 1243714149049851, Int.negSucc 26130068595784,
    Int.negSucc 529474358205076, Int.ofNat 417350531319641, Int.negSucc 30617243055373, Int.negSucc 244676519891791, Int.ofNat 165804901965295, Int.ofNat 75776961738953, Int.negSucc 183092754878726, Int.ofNat 30777020798241,
    Int.ofNat 157537206640790, Int.negSucc 91451830463120, Int.negSucc 87810067678241, Int.ofNat 113998818470789, Int.ofNat 20357207420300, Int.negSucc 106530325198438, Int.ofNat 10573028023650, Int.ofNat 80428718578350,
    Int.negSucc 12686560502189, Int.negSucc 49860882839540, Int.ofNat 6156620144729, Int.ofNat 25437511006551, Int.negSucc 1384357832408, Int.negSucc 10361039462498, Int.negSucc 411603959288, Int.ofNat 2962496717788,
    Int.ofNat 680796260858, Int.negSucc 312136363806, Int.negSucc 451185202601, Int.negSucc 159225124427, Int.ofNat 169167829532, Int.ofNat 72921161137, Int.negSucc 21206395468, Int.negSucc 10051488725,
    Int.negSucc 6581669824, Int.ofNat 140454771, Int.ofNat 1645251539, Int.ofNat 215572492, Int.ofNat 142572244, Int.negSucc 61939148, Int.negSucc 16659798, Int.negSucc 9797329,
    Int.negSucc 1836811, Int.negSucc 439062, Int.negSucc 54332, Int.negSucc 7208, Int.negSucc 531, Int.negSucc 36, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11660176437304607, Int.ofNat 22333239025282343, Int.negSucc 19235201113632154, Int.ofNat 13663402532686009, Int.negSucc 5393652108281204, Int.negSucc 5231909475770456, Int.ofNat 16735488780434474, Int.negSucc 26472228333703168,
    Int.ofNat 31144277180865647, Int.negSucc 28316038423907490, Int.ofNat 17877548447653290, Int.negSucc 3108815532930302, Int.negSucc 10201383915360896, Int.ofNat 16236680323490828, Int.negSucc 12927959116218224, Int.ofNat 3716910315880997,
    Int.ofNat 4541751781418547, Int.negSucc 6887911399904394, Int.ofNat 3791128062159133, Int.ofNat 490149417114002, Int.negSucc 2390975128950514, Int.ofNat 1704964324709257, Int.negSucc 206104086041932, Int.negSucc 660351491868881,
    Int.ofNat 671538663583641, Int.negSucc 245133790699721, Int.negSucc 185431538648943, Int.ofNat 319933503554948, Int.negSucc 127316607538641, Int.negSucc 128652126385028, Int.ofNat 142409030562762, Int.ofNat 19041571355114,
    Int.negSucc 94312672931847, Int.ofNat 6213123875349, Int.ofNat 89799121555685, Int.negSucc 2790273589576, Int.negSucc 96134599101554, Int.negSucc 6592060687625, Int.ofNat 79298713490917, Int.ofNat 12715087221118,
    Int.negSucc 47584543146573, Int.negSucc 12547067891625, Int.ofNat 20336821993608, Int.ofNat 8723614161298, Int.negSucc 5079416817957, Int.negSucc 4795867299189, Int.negSucc 558048824674, Int.ofNat 2219728848545,
    Int.ofNat 1287979817685, Int.negSucc 830077183342, Int.negSucc 617275681702, Int.ofNat 182560582497, Int.ofNat 131732820484, Int.ofNat 14611668790, Int.negSucc 4638662755, Int.negSucc 18969438735,
    Int.negSucc 2474090420, Int.ofNat 2094555728, Int.ofNat 578597384, Int.ofNat 485656821, Int.negSucc 79812278, Int.negSucc 21058604, Int.negSucc 22843355, Int.negSucc 4628882,
    Int.negSucc 1290191, Int.negSucc 170571, Int.negSucc 24680, Int.negSucc 1909, Int.negSucc 133, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9364313124109613, Int.ofNat 19161032597088892, Int.negSucc 20367523262138023, Int.ofNat 22008614723836489, Int.negSucc 23485360661339526, Int.ofNat 23888317241043345, Int.negSucc 22164229017293228, Int.ofNat 17453883560434924,
    Int.negSucc 9673108762491041, Int.ofNat 6657853141337, Int.ofNat 9045140228168348, Int.negSucc 14406201398038018, Int.ofNat 13931194394791627, Int.negSucc 7955794851180713, Int.negSucc 243882975928077, Int.ofNat 6098512809226109,
    Int.negSucc 6800795943689460, Int.ofNat 3282346153142845, Int.ofNat 859633405509321, Int.negSucc 2673184851644161, Int.ofNat 1899899781701232, Int.negSucc 242980319260060, Int.negSucc 760932937545926, Int.ofNat 817384925000820,
    Int.negSucc 316417022179138, Int.negSucc 200970439283234, Int.ofNat 426561079771534, Int.negSucc 263989809140704, Int.negSucc 126241444813511, Int.ofNat 286904440322861, Int.negSucc 119158521496613, Int.negSucc 123441144726624,
    Int.ofNat 177486112558687, Int.ofNat 11639500661927, Int.negSucc 113419220320052, Int.ofNat 18996130040953, Int.ofNat 31824262995665, Int.negSucc 21700635280047, Int.ofNat 12596494862359, Int.ofNat 22293663212761,
    Int.negSucc 21102819762609, Int.negSucc 20626753977803, Int.ofNat 14509737231190, Int.ofNat 15409072969494, Int.negSucc 7016960148353, Int.negSucc 8981086267533, Int.ofNat 2617752663461, Int.ofNat 3854783319794,
    Int.negSucc 654461245003, Int.negSucc 1043971741681, Int.negSucc 22727909571, Int.ofNat 97563061278, Int.ofNat 107042011170, Int.ofNat 28743536213, Int.negSucc 35714322874, Int.negSucc 8319225104,
    Int.ofNat 571819422, Int.ofNat 950933361, Int.ofNat 1226979730, Int.negSucc 44247629, Int.negSucc 108627, Int.negSucc 48185880, Int.negSucc 10581691, Int.negSucc 3533878,
    Int.negSucc 500398, Int.negSucc 79248, Int.negSucc 6431, Int.negSucc 463, Int.negSucc 14, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6096221921161198, Int.negSucc 11882874412865786, Int.ofNat 10911083554572809, Int.negSucc 9155511436974857, Int.ofNat 6474551782126280, Int.negSucc 2812058879162000, Int.negSucc 1670332874015590, Int.ofNat 6409788228312040,
    Int.negSucc 10441546316518281, Int.ofNat 12496564519495448, Int.negSucc 11580265194508968, Int.ofNat 7493061486839770, Int.negSucc 1474508866244876, Int.negSucc 4158007439146665, Int.ofNat 6893958860704345, Int.negSucc 5775363457662342,
    Int.ofNat 2055919163516550, Int.ofNat 1529623190087979, Int.negSucc 2885192484814573, Int.ofNat 1992509249635618, Int.negSucc 286976580030594, Int.negSucc 765549883939243, Int.ofNat 875451429238936, Int.negSucc 411153280423621,
    Int.negSucc 121166340313974, Int.ofNat 380270239934257, Int.negSucc 302309687261344, Int.negSucc 51967438910971, Int.ofNat 289523949947854, Int.negSucc 167234678228242, Int.negSucc 120150893709904, Int.ofNat 236761241791539,
    Int.negSucc 32830907020873, Int.negSucc 181575167542969, Int.ofNat 115185570156051, Int.ofNat 83735448491681, Int.negSucc 133242327996527, Int.negSucc 16988872339393, Int.ofNat 110733376407639, Int.negSucc 5857145274809,
    Int.negSucc 73069472711935, Int.ofNat 6278517134272, Int.ofNat 39117624974908, Int.negSucc 2400341838356, Int.negSucc 16618269280793, Int.ofNat 128926015338, Int.ofNat 5017681335034, Int.ofNat 572378916425,
    Int.negSucc 663645277806, Int.negSucc 527388722711, Int.negSucc 201738761787, Int.ofNat 243563011987, Int.ofNat 107929975902, Int.negSucc 44089380120, Int.negSucc 15737733925, Int.negSucc 6138587988,
    Int.ofNat 619299406, Int.ofNat 2489458664, Int.ofNat 137231588, Int.ofNat 107845936, Int.negSucc 90524422, Int.negSucc 21606851, Int.negSucc 9027478, Int.negSucc 1373855,
    Int.negSucc 239153, Int.negSucc 20347, Int.negSucc 1514, Int.negSucc 48, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2864063808197559, Int.negSucc 5951823559711065, Int.ofNat 6539215008559413, Int.negSucc 7453341166053377, Int.ofNat 8464011472956263, Int.negSucc 9348725595213408, Int.ofNat 9679325375968317, Int.negSucc 9090334557839951,
    Int.ofNat 7214188480824990, Int.negSucc 4073176700624567, Int.ofNat 110814621247338, Int.ofNat 3642982344705756, Int.negSucc 5942829986108790, Int.ofNat 5883494446011281, Int.negSucc 3533657157108880, Int.ofNat 189571934396265,
    Int.ofNat 2385195410770353, Int.negSucc 2967911885585287, Int.ofNat 1815309742432747, Int.negSucc 126817786645048, Int.negSucc 929269508386139, Int.ofNat 1037895534066234, Int.negSucc 572321865631322, Int.negSucc 17891048974659,
    Int.ofNat 395561545321657, Int.negSucc 421117257748388, Int.ofNat 131647037542127, Int.ofNat 201136764861753, Int.negSucc 259828021056156, Int.ofNat 19339715702295, Int.ofNat 179779540259219, Int.negSucc 97377339220811,
    Int.negSucc 91397801570307, Int.ofNat 130614494298316, Int.ofNat 36976963754987, Int.negSucc 144837808507678, Int.negSucc 14100608092212, Int.ofNat 123889092651689, Int.ofNat 9603665282063, Int.negSucc 79235377586311,
    Int.negSucc 9330474037770, Int.ofNat 37248995922949, Int.ofNat 7484786978481, Int.negSucc 11494806468914, Int.negSucc 4745587974659, Int.ofNat 739686128443, Int.ofNat 2555880894690, Int.ofNat 1519979002055,
    Int.negSucc 1145986862617, Int.negSucc 894315779341, Int.ofNat 334737158904, Int.ofNat 218488881265, Int.negSucc 15999828912, Int.negSucc 15065980216, Int.negSucc 22194419076, Int.negSucc 2072049725,
    Int.ofNat 4013251688, Int.ofNat 588355931, Int.ofNat 438967614, Int.negSucc 146526761, Int.negSucc 38109618, Int.negSucc 21507395, Int.negSucc 3534440, Int.negSucc 679577,
    Int.negSucc 60575, Int.negSucc 4650, Int.negSucc 150, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3168360029540166, Int.ofNat 6257786008721163, Int.negSucc 5989477430151913, Int.ofNat 5486338863647328, Int.negSucc 4656018030775410, Int.ofNat 3435889286382723, Int.negSucc 1783897932432081, Int.negSucc 206339001748849,
    Int.ofNat 2312426007618435, Int.negSucc 4107153852305283, Int.ofNat 5094220151360429, Int.negSucc 4839640383532110, Int.ofNat 3275382165513739, Int.negSucc 860348305109245, Int.negSucc 1481076825076202, Int.ofNat 2758431758331933,
    Int.negSucc 2537721872478841, Int.ofNat 1195786914793320, Int.ofNat 303735926405237, Int.negSucc 1141279113950590, Int.ofNat 1123553895299890, Int.negSucc 548408786372612, Int.negSucc 94757794476947, Int.ofNat 525381957067523,
    Int.negSucc 560050424258027, Int.ofNat 212701033684348, Int.ofNat 210569314319164, Int.negSucc 412177479712561, Int.ofNat 191443493440037, Int.ofNat 166449944223305, Int.negSucc 239241417560264, Int.ofNat 65836819243838,
    Int.ofNat 138461881615926, Int.negSucc 121369884027227, Int.negSucc 65480926973250, Int.ofNat 72045326596393, Int.ofNat 28411218370350, Int.negSucc 15964752279462, Int.negSucc 3358748595810, Int.negSucc 9752263110292,
    Int.negSucc 11795472464407, Int.ofNat 12561132041097, Int.ofNat 15316750597486, Int.negSucc 7961962610092, Int.negSucc 11344671299644, Int.ofNat 3755993537397, Int.ofNat 5662505149779, Int.negSucc 1321954865301,
    Int.negSucc 1787205759252, Int.ofNat 206522311180, Int.ofNat 261067007495, Int.ofNat 85900408353, Int.ofNat 17033168751, Int.negSucc 49635142375, Int.negSucc 9667336910, Int.ofNat 4521820163,
    Int.ofNat 1351978982, Int.ofNat 1240634514, Int.negSucc 187421063, Int.negSucc 53059620, Int.negSucc 47750270, Int.negSucc 8528484, Int.negSucc 1821507, Int.negSucc 169975,
    Int.negSucc 13455, Int.negSucc 444, Int.negSucc 25, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 591437016550506, Int.ofNat 1274174348434237, Int.negSucc 1583524614196162, Int.ofNat 2046058979114403, Int.negSucc 2658884430819839, Int.ofNat 3293821103940479, Int.negSucc 3871654087334383, Int.ofNat 4174921209821298,
    Int.negSucc 4072189019790644, Int.ofNat 3374120382140293, Int.negSucc 2117704404372762, Int.ofNat 450352541004973, Int.ofNat 1186759316262990, Int.negSucc 2303579023807713, Int.ofNat 2504117727148307, Int.negSucc 1748461762411306,
    Int.ofNat 490671667732039, Int.ofNat 673417809599263, Int.negSucc 1175096925015334, Int.ofNat 1009047786745109, Int.negSucc 405406603876204, Int.negSucc 214654137633391, Int.ofNat 561499158025675, Int.negSucc 556229394497690,
    Int.ofNat 168941773205522, Int.ofNat 264558711000820, Int.negSucc 455453111988876, Int.ofNat 239865474861009, Int.ofNat 197871011955667, Int.negSucc 352437288693540, Int.ofNat 136677625679831, Int.ofNat 182261760804583,
    Int.negSucc 253475976913479, Int.ofNat 3780200651998, Int.ofNat 184039540179613, Int.negSucc 99411044342241, Int.negSucc 77670181366696, Int.ofNat 115711203231540, Int.ofNat 15366470945041, Int.negSucc 90727395611414,
    Int.ofNat 3937858897896, Int.ofNat 55449645280193, Int.negSucc 4813722497851, Int.negSucc 26786953128506, Int.ofNat 2211616137015, Int.ofNat 9590464851774, Int.negSucc 382086644380, Int.negSucc 2043820933668,
    Int.negSucc 314441759791, Int.ofNat 9604836846, Int.ofNat 281410833720, Int.ofNat 116890918741, Int.negSucc 81978123849, Int.negSucc 24065473231, Int.ofNat 858140227, Int.ofNat 2082536076,
    Int.ofNat 2872001813, Int.negSucc 127829859, Int.negSucc 37779660, Int.negSucc 98613118, Int.negSucc 19314537, Int.negSucc 4612498, Int.negSucc 450275, Int.negSucc 36719,
    Int.negSucc 1239, Int.negSucc 73, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1675909521977036, Int.negSucc 3345138590377656, Int.ofNat 3295901480293546, Int.negSucc 3195690824623409, Int.ofNat 2987918478208342, Int.negSucc 2633177262633231, Int.ofNat 2083494915558261, Int.negSucc 1313630002309409,
    Int.ofNat 369060082700737, Int.ofNat 674614236904401, Int.negSucc 1598150794556787, Int.ofNat 2225458268102005, Int.negSucc 2296195753109222, Int.ofNat 1810714586183149, Int.negSucc 840916500003667, Int.negSucc 209024046744811,
    Int.ofNat 992352041960394, Int.negSucc 1218021794699148, Int.ofNat 903881304757769, Int.negSucc 315131353437558, Int.negSucc 277779054347396, Int.ofNat 578892641158279, Int.negSucc 542941775675964, Int.ofNat 191964977560659,
    Int.ofNat 234932777984479, Int.negSucc 419224450311330, Int.ofNat 245182610072194, Int.ofNat 138439552483470, Int.negSucc 340461459653024, Int.ofNat 158747545208708, Int.ofNat 175660079949284, Int.negSucc 260394780231768,
    Int.ofNat 32396729591034, Int.ofNat 200953686539255, Int.negSucc 163268400196003, Int.negSucc 101299033029000, Int.ofNat 187587304258048, Int.ofNat 36185489425494, Int.negSucc 141339717662792, Int.negSucc 10345456015644,
    Int.ofNat 78569212490442, Int.ofNat 3572174695267, Int.negSucc 32085288558171, Int.negSucc 2226044226436, Int.ofNat 8226090151221, Int.ofNat 1778888421899, Int.negSucc 151092734964, Int.negSucc 1209272331363,
    Int.negSucc 848706234046, Int.ofNat 526240791038, Int.ofNat 314962736382, Int.negSucc 95902970135, Int.negSucc 42097996222, Int.negSucc 12645168655, Int.ofNat 1449611352, Int.ofNat 5690352348,
    Int.ofNat 217421132, Int.ofNat 86445957, Int.negSucc 188791932, Int.negSucc 41068424, Int.negSucc 11050343, Int.negSucc 1127654, Int.negSucc 94677, Int.negSucc 3261,
    Int.negSucc 198, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 123864303632408, Int.ofNat 208278927170912, Int.negSucc 49409317014512, Int.negSucc 185522611468161, Int.ofNat 528149430882505, Int.negSucc 918855292790878, Int.ofNat 1356541598621635, Int.negSucc 1744589089730948,
    Int.ofNat 2030668302989052, Int.negSucc 2095907335300988, Int.ofNat 1882194988046987, Int.negSucc 1355337324060138, Int.ofNat 581357091504115, Int.ofNat 266627625754253, Int.negSucc 975007415353486, Int.ofNat 1309375557631537,
    Int.negSucc 1197571702367800, Int.ofNat 698231413182445, Int.negSucc 42206695192544, Int.negSucc 502378497480255, Int.ofNat 750900325710394, Int.negSucc 611260242821404, Int.ofNat 195303586433012, Int.ofNat 263966652153001,
    Int.negSucc 501574708128899, Int.ofNat 332700725988876, Int.ofNat 45753578467676, Int.negSucc 318169741117660, Int.ofNat 262098973945213, Int.ofNat 69462080849187, Int.negSucc 231544615929569, Int.ofNat 98868199991135,
    Int.ofNat 99151183003199, Int.negSucc 167768717833328, Int.negSucc 19113261410640, Int.ofNat 162588307290016, Int.negSucc 112676198454, Int.negSucc 109743351088873, Int.negSucc 3439200905281, Int.ofNat 49731800034958,
    Int.ofNat 6671432417813, Int.negSucc 10641968090225, Int.negSucc 6035384660392, Int.negSucc 4390810232019, Int.ofNat 4022874286222, Int.ofNat 5401749544763, Int.negSucc 2074592078114, Int.negSucc 2509314502300,
    Int.ofNat 671061504676, Int.ofNat 587029272946, Int.negSucc 46648053306, Int.negSucc 47217959081, Int.negSucc 43564154586, Int.negSucc 3744656937, Int.ofNat 9706520857, Int.ofNat 1173674268,
    Int.ofNat 496917115, Int.negSucc 333053821, Int.negSucc 81984460, Int.negSucc 25079243, Int.negSucc 2673227, Int.negSucc 230946, Int.negSucc 8119, Int.negSucc 508,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 867290229414441, Int.ofNat 1733356139791226, Int.negSucc 1761161399464639, Int.ofNat 1770055480350673, Int.negSucc 1774029610481273, Int.ofNat 1711583739169049, Int.negSucc 1582313815332787, Int.ofNat 1328021015719932,
    Int.negSucc 954763601236409, Int.ofNat 453326336832755, Int.ofNat 123514518248005, Int.negSucc 684824795188880, Int.ofNat 1129140244894324, Int.negSucc 1305272033426658, Int.ofNat 1186813426099240, Int.negSucc 734247416270919,
    Int.ofNat 135793046370887, Int.ofNat 467256219415839, Int.negSucc 826069869376952, Int.ofNat 830718138464403, Int.negSucc 508247546629542, Int.negSucc 41883028528705, Int.ofNat 475292988551520, Int.negSucc 634610402364857,
    Int.ofNat 371585664512272, Int.ofNat 113587923029123, Int.negSucc 417161255184407, Int.ofNat 392247657517260, Int.negSucc 13494742410048, Int.negSucc 295615961443113, Int.ofNat 235033968434058, Int.ofNat 110592278025,
    Int.negSucc 199193979661768, Int.ofNat 133438874295413, Int.ofNat 88871884002841, Int.negSucc 108054021586222, Int.negSucc 2562596391364, Int.ofNat 45854511497677, Int.negSucc 38610719766256, Int.negSucc 8476410036344,
    Int.ofNat 43433923912574, Int.negSucc 3477482331345, Int.negSucc 30158292870614, Int.ofNat 4192838006937, Int.ofNat 14608411491405, Int.negSucc 2158706962323, Int.negSucc 4661078330555, Int.ofNat 477283423594,
    Int.ofNat 775240436262, Int.ofNat 123304053403, Int.ofNat 1899112750, Int.negSucc 98190020098, Int.negSucc 19512611767, Int.ofNat 13891577669, Int.ofNat 3209516771, Int.ofNat 1540452950,
    Int.negSucc 535626524, Int.negSucc 153583696, Int.negSucc 53984228, Int.negSucc 6005665, Int.negSucc 533612, Int.negSucc 19142, Int.negSucc 1232, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 347741205148711, Int.negSucc 656499884541549, Int.ofNat 598925097587509, Int.negSucc 458382653455679, Int.ofNat 297466073033771, Int.negSucc 48047003065986, Int.negSucc 208166533833486, Int.ofNat 531556121365995,
    Int.negSucc 804808906585296, Int.ofNat 1067597728327545, Int.negSucc 1174868466316261, Int.ofNat 1158270551278486, Int.negSucc 912595483607595, Int.ofNat 513824737848492, Int.ofNat 1361771207376, Int.negSucc 498246260025802,
    Int.ofNat 806705929971830, Int.negSucc 872225216318315, Int.ofNat 585615921541748, Int.negSucc 136296380987430, Int.negSucc 376374997474250, Int.ofNat 659478117491065, Int.negSucc 582735454751385, Int.ofNat 206813230463441,
    Int.ofNat 306268445215322, Int.negSucc 536179910815281, Int.ofNat 382355554801371, Int.ofNat 46959088834492, Int.negSucc 406631521216307, Int.ofNat 338229523941195, Int.ofNat 9598045010343, Int.negSucc 287152900691686,
    Int.ofNat 239094046970854, Int.ofNat 54571339024547, Int.negSucc 227220470803667, Int.ofNat 109767558112006, Int.ofNat 120624654086430, Int.negSucc 148939685922345, Int.negSucc 41283646824366, Int.ofNat 113247776006546,
    Int.ofNat 7572365310941, Int.negSucc 61598469524209, Int.ofNat 872093840790, Int.ofNat 24188544646279, Int.negSucc 837384888501, Int.negSucc 6038041162643, Int.negSucc 259581925367, Int.ofNat 503241764883,
    Int.ofNat 453305918029, Int.ofNat 181878336950, Int.negSucc 174744726850, Int.negSucc 55174650657, Int.ofNat 15102716556, Int.ofNat 6850417213, Int.ofNat 3819333735, Int.negSucc 769228257,
    Int.negSucc 269700020, Int.negSucc 110332152, Int.negSucc 12799934, Int.negSucc 1169154, Int.negSucc 42791, Int.negSucc 2829, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 446187895154344, Int.negSucc 893131573613478, Int.ofNat 940295463951261, Int.negSucc 982712877158773, Int.ofNat 1051520895012176, Int.negSucc 1094971535613811, Int.ofNat 1121704283597410, Int.negSucc 1089027515847963,
    Int.ofNat 981106727190230, Int.negSucc 787567185196135, Int.ofNat 484336215912729, Int.negSucc 130052180404268, Int.negSucc 278620245298303, Int.ofNat 601704939168485, Int.negSucc 825514252769145, Int.ofNat 808604450135221,
    Int.negSucc 593878036257938, Int.ofNat 189474845745057, Int.ofNat 256771187214217, Int.negSucc 568751149609016, Int.ofNat 638519282257879, Int.negSucc 379878500571143, Int.negSucc 43858581334128, Int.ofNat 426226613847053,
    Int.negSucc 523492682033594, Int.ofNat 250432810468552, Int.ofNat 175320771810168, Int.negSucc 431595834374869, Int.ofNat 318178200077353, Int.ofNat 74665005896590, Int.negSucc 354348689759322, Int.ofNat 236630318972568,
    Int.ofNat 78879977752542, Int.negSucc 271731744992196, Int.ofNat 159387183413922, Int.ofNat 165058502779315, Int.negSucc 220546821587770, Int.negSucc 67181368105615, Int.ofNat 162150369206862, Int.ofNat 19032872647798,
    Int.negSucc 80981233982101, Int.negSucc 3928432336320, Int.ofNat 26916412907715, Int.ofNat 1528818716152, Int.negSucc 4206582917042, Int.negSucc 1480037353586, Int.negSucc 862328593473, Int.ofNat 911919398874,
    Int.ofNat 607100126346, Int.negSucc 253592829229, Int.negSucc 122671864739, Int.ofNat 6803358169, Int.ofNat 12452219208, Int.ofNat 8269281635, Int.negSucc 942165760, Int.negSucc 443111879,
    Int.negSucc 214312348, Int.negSucc 25905328, Int.negSucc 2431586, Int.negSucc 90784, Int.negSucc 6164, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 411479535607561, Int.ofNat 800530594972599, Int.negSucc 771668699348572, Int.ofNat 693508793679277, Int.negSucc 600258730742042, Int.ofNat 449192526145083, Int.negSucc 274250473990518, Int.ofNat 44708830574711,
    Int.ofNat 198937428427648, Int.negSucc 457589133094793, Int.ofNat 681671472362155, Int.negSucc 833531454705854, Int.ofNat 874554725299429, Int.negSucc 756996415063655, Int.ofNat 505194334818341, Int.negSucc 128206207633509,
    Int.negSucc 255580484374514, Int.ofNat 555558891267316, Int.negSucc 657041874309883, Int.ofNat 498893330132194, Int.negSucc 165537279858893, Int.negSucc 242672517811396, Int.ofNat 480107091625174, Int.negSucc 436020208439028,
    Int.ofNat 145737253599497, Int.ofNat 247725424710737, Int.negSucc 391515178145462, Int.ofNat 240545980561372, Int.ofNat 84985784725746, Int.negSucc 340244836742670, Int.ofNat 198101834110107, Int.ofNat 95464536429567,
    Int.negSucc 227239518149851, Int.ofNat 151400267097894, Int.ofNat 131499681211922, Int.negSucc 220665017054049, Int.negSucc 48954779480369, Int.ofNat 156241912579528, Int.ofNat 12310229852054, Int.negSucc 67462423806201,
    Int.negSucc 3254671265731, Int.ofNat 13389604310044, Int.ofNat 2844219352398, Int.ofNat 4065452299074, Int.negSucc 2622015455805, Int.negSucc 4140526111120, Int.ofNat 1341088807485, Int.ofNat 1416070329312,
    Int.negSucc 287765842831, Int.negSucc 234092681320, Int.negSucc 21944650228, Int.ofNat 19824196376, Int.ofNat 16188934358, Int.negSucc 857152512, Int.negSucc 679025087, Int.negSucc 395996318,
    Int.negSucc 49828635, Int.negSucc 4804815, Int.negSucc 182969, Int.negSucc 12754, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 276725934575811, Int.ofNat 581590336727438, Int.negSucc 602086908793278, Int.ofNat 674736041208951, Int.negSucc 730015983787286, Int.ofNat 822067103111875, Int.negSucc 874305444451851, Int.ofNat 930975974309341,
    Int.negSucc 913933059760647, Int.ofNat 854862014692837, Int.negSucc 696582906342748, Int.ofNat 463258909866124, Int.negSucc 160621656126556, Int.negSucc 186181932080698, Int.ofNat 476773379148683, Int.negSucc 701315957768054,
    Int.ofNat 709726449525972, Int.negSucc 569316604827402, Int.ofNat 222375635004578, Int.ofNat 160563828176793, Int.negSucc 457323791017021, Int.ofNat 565529055466075, Int.negSucc 353193637062828, Int.ofNat 34485278906870,
    Int.ofNat 315117181792425, Int.negSucc 416994472116205, Int.ofNat 206139011516765, Int.ofNat 70059416138574, Int.negSucc 310196670465573, Int.ofNat 224720215390396, Int.ofNat 58548165623138, Int.negSucc 180025157817282,
    Int.ofNat 154584475989020, Int.ofNat 36745900835474, Int.negSucc 178859347163665, Int.ofNat 31712780187987, Int.ofNat 92960346252997, Int.negSucc 31424138727628, Int.negSucc 10412867650138, Int.ofNat 12814948769717,
    Int.negSucc 23566789104220, Int.negSucc 618951973576, Int.ofNat 21700342565848, Int.negSucc 2554999684259, Int.negSucc 10118163728573, Int.ofNat 1433455444268, Int.ofNat 2737637167637, Int.negSucc 199855761402,
    Int.negSucc 397440523553, Int.negSucc 86461786054, Int.ofNat 27778387754, Int.ofNat 29169520404, Int.negSucc 173920872, Int.negSucc 965592449, Int.negSucc 696606500, Int.negSucc 91162262,
    Int.negSucc 9028018, Int.negSucc 350611, Int.negSucc 25083, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 372181440136455, Int.negSucc 743091799771331, Int.ofNat 709228826347008, Int.negSucc 671553894761420, Int.ofNat 588633703657903, Int.negSucc 500450771674982, Int.ofNat 347602038521766, Int.negSucc 196099590976111,
    Int.negSucc 31308741389445, Int.ofNat 228258576291064, Int.negSucc 480772073499923, Int.ofNat 640827849760033, Int.negSucc 790326429928533, Int.ofNat 775905056559077, Int.negSucc 672048497565284, Int.ofNat 407849433301792,
    Int.negSucc 55862022519374, Int.negSucc 287861797737299, Int.ofNat 583624376967294, Int.negSucc 624987352580588, Int.ofNat 502979677560651, Int.negSucc 137801421488036, Int.negSucc 237852574377755, Int.ofNat 463948122180437,
    Int.negSucc 468652971534656, Int.ofNat 152447828518495, Int.ofNat 169109679987219, Int.negSucc 361265340328729, Int.ofNat 288582507920141, Int.ofNat 29706856763015, Int.negSucc 225337691960715, Int.ofNat 213354294386174,
    Int.negSucc 35481201815400, Int.negSucc 165161183559913, Int.ofNat 147659355874040, Int.ofNat 11682157801756, Int.negSucc 114964181930192, Int.ofNat 79099343356674, Int.ofNat 51405704728235, Int.negSucc 83611361952387,
    Int.negSucc 12798516353968, Int.ofNat 49724417639203, Int.ofNat 147100764264, Int.negSucc 19216148157710, Int.ofNat 781774224298, Int.ofNat 4641884475783, Int.ofNat 107978224442, Int.negSucc 611713467373,
    Int.negSucc 204602694956, Int.ofNat 33793005041, Int.ofNat 48880922475, Int.ofNat 1603133689, Int.negSucc 1263439581, Int.negSucc 1167500390, Int.negSucc 158745539, Int.negSucc 16142144,
    Int.negSucc 639279, Int.negSucc 46931, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 228094412803019, Int.negSucc 493262237333102, Int.ofNat 494576565397372, Int.negSucc 566038369870596, Int.ofNat 597675311547815, Int.negSucc 684835352953950, Int.ofNat 722317892866985, Int.negSucc 784341917901820,
    Int.ofNat 781363201471657, Int.negSucc 754517401038441, Int.ofNat 652529927486789, Int.negSucc 478050963295980, Int.ofNat 252119712931716, Int.ofNat 52072198315373, Int.negSucc 317402098332765, Int.ofNat 584144787152221,
    Int.negSucc 677397639583574, Int.ofNat 655429186966523, Int.negSucc 419886745144968, Int.ofNat 71167781359720, Int.ofNat 285463878800065, Int.negSucc 554749645397362, Int.ofNat 543239740043898, Int.negSucc 324921683909120,
    Int.negSucc 63155185637435, Int.ofNat 389356019754121, Int.negSucc 444521151397265, Int.ofNat 244186768966312, Int.ofNat 112703266396540, Int.negSucc 348577047543113, Int.ofNat 279254499871756, Int.negSucc 2871254942539,
    Int.negSucc 224295059490373, Int.ofNat 233317160862099, Int.negSucc 27817944016650, Int.negSucc 215262564526098, Int.ofNat 168154736365147, Int.ofNat 110286264079929, Int.negSucc 155884149112602, Int.negSucc 35481162810640,
    Int.ofNat 85903648589608, Int.ofNat 6588169209551, Int.negSucc 31153017479794, Int.negSucc 985282126348, Int.ofNat 7090972290438, Int.ofNat 727461721608, Int.negSucc 863340690500, Int.negSucc 392657093990,
    Int.ofNat 34053262950, Int.ofNat 76704093185, Int.ofNat 5086283833, Int.negSucc 1498303314, Int.negSucc 1865475976, Int.negSucc 263275994, Int.negSucc 27483683, Int.negSucc 1109872,
    Int.negSucc 83596, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 271684848907152, Int.ofNat 547788255491493, Int.negSucc 515791373327416, Int.ofNat 491523371569061, Int.negSucc 422782743965813, Int.ofNat 359624913517151, Int.negSucc 240410733224160, Int.ofNat 127976346279517,
    Int.ofNat 44537092207916, Int.negSucc 197216964745468, Int.ofNat 389065728748707, Int.negSucc 527874308365080, Int.ofNat 647897276476222, Int.negSucc 669820279970196, Int.ofNat 599322958450241, Int.negSucc 420149156692103,
    Int.ofNat 134800906057321, Int.ofNat 168536457233441, Int.negSucc 458323242370560, Int.ofNat 595036880158864, Int.negSucc 548729424550023, Int.ofNat 306219159003957, Int.ofNat 68822527802923, Int.negSucc 384133601309190,
    Int.ofNat 519158263438123, Int.negSucc 381734688898073, Int.ofNat 17428967476271, Int.ofNat 303469820580938, Int.negSucc 421239987923273, Int.ofNat 248908110794827, Int.ofNat 135524890948581, Int.negSucc 326223280224299,
    Int.ofNat 227661656196150, Int.ofNat 12739653821923, Int.negSucc 290722255537296, Int.ofNat 216421544260126, Int.ofNat 175357898091196, Int.negSucc 220985535662564, Int.negSucc 66284181674046, Int.ofNat 124439987277375,
    Int.ofNat 16825207352849, Int.negSucc 44765935634034, Int.negSucc 4015131693066, Int.ofNat 9911123341332, Int.ofNat 1705190534123, Int.negSucc 1126217742612, Int.negSucc 659426003686, Int.ofNat 24096076192,
    Int.ofNat 113257289558, Int.ofNat 10894775811, Int.negSucc 1562323460, Int.negSucc 2843455480, Int.negSucc 416090779, Int.negSucc 44585651, Int.negSucc 1835879, Int.negSucc 141860,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 202268301684549, Int.ofNat 409506737767717, Int.negSucc 429456824170658, Int.ofNat 455704998622363, Int.negSucc 495395613449512, Int.ofNat 529405557488167, Int.negSucc 571654323995255, Int.ofNat 586242682767156,
    Int.negSucc 597905300406505, Int.ofNat 552717863488303, Int.negSucc 489915976654608, Int.ofNat 349376404347376, Int.negSucc 186451313024354, Int.negSucc 34879318337871, Int.ofNat 251570171188310, Int.negSucc 439731899772420,
    Int.ofNat 562258011930463, Int.negSucc 537380631118364, Int.ofNat 412680308802448, Int.negSucc 127435209802894, Int.negSucc 169725913921680, Int.ofNat 423284340403774, Int.negSucc 527428627742983, Int.ofNat 364773653729608,
    Int.negSucc 95097735126346, Int.negSucc 267030913348483, Int.ofNat 450880399827357, Int.negSucc 328779209335291, Int.ofNat 76879263282258, Int.ofNat 287959982277550, Int.negSucc 383841860452576, Int.ofNat 120938606251056,
    Int.ofNat 119491207415771, Int.negSucc 303861531535237, Int.ofNat 198043518951003, Int.ofNat 225253224707383, Int.negSucc 258047490375721, Int.negSucc 98459049524384, Int.ofNat 157209306826512, Int.ofNat 29442824944520,
    Int.negSucc 58119792048538, Int.negSucc 8073311195940, Int.ofNat 12803182153465, Int.ofNat 3004166155984, Int.negSucc 1366515264918, Int.negSucc 999982598071, Int.ofNat 89223692, Int.ofNat 157927442741,
    Int.ofNat 19474788359, Int.negSucc 1328897734, Int.negSucc 4136765892, Int.negSucc 626972380, Int.negSucc 68953275, Int.negSucc 2894981, Int.negSucc 229480, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 165758928946319, Int.negSucc 342023960398200, Int.ofNat 311440126904121, Int.negSucc 298390545292510, Int.ofNat 245430931895491, Int.negSucc 200023441959413, Int.ofNat 120517115505024, Int.negSucc 34287813181799,
    Int.negSucc 68478500646823, Int.ofNat 190776733051603, Int.negSucc 291686853961949, Int.ofNat 414350048145848, Int.negSucc 456650287537523, Int.ofNat 506809770282938, Int.negSucc 422188301318455, Int.ofNat 327429832749281,
    Int.negSucc 110400312263651, Int.negSucc 106765148842180, Int.ofNat 310917988342903, Int.negSucc 466887919730673, Int.ofNat 421206318638132, Int.negSucc 314580696793354, Int.ofNat 8216995107809, Int.ofNat 248996774537320,
    Int.negSucc 393307533124817, Int.ofNat 398578087868220, Int.negSucc 93787577699031, Int.negSucc 158383328665922, Int.ofNat 343229532159603, Int.negSucc 325998555290762, Int.negSucc 34448930079919, Int.ofNat 232563752015340,
    Int.negSucc 244469239984406, Int.ofNat 117227865251520, Int.ofNat 241346681765492, Int.negSucc 253769424002550, Int.negSucc 123108639328835, Int.ofNat 176274806780329, Int.ofNat 41767355489433, Int.negSucc 68925993339690,
    Int.negSucc 12510760937332, Int.ofNat 15395444350896, Int.ofNat 4484195598825, Int.negSucc 1551312698316, Int.negSucc 1391449431340, Int.negSucc 39541959770, Int.ofNat 208559679724, Int.ofNat 30882369355,
    Int.negSucc 682385218, Int.negSucc 5746992099, Int.negSucc 901120131, Int.negSucc 101709300, Int.negSucc 4354044, Int.negSucc 354054, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 160790361156434, Int.negSucc 290844600170750, Int.ofNat 335900289582041, Int.negSucc 315800768116190, Int.ofNat 372741166879661, Int.negSucc 353867560035774, Int.ofNat 411531247985113, Int.negSucc 377974728571645,
    Int.ofNat 413553336842604, Int.negSucc 344950508208234, Int.ofNat 326696910825604, Int.negSucc 209743268424240, Int.ofNat 114455846637213, Int.ofNat 32169397050234, Int.negSucc 184207530294419, Int.ofNat 285991922803589,
    Int.negSucc 404120218788947, Int.ofNat 355752458256669, Int.negSucc 322471932919253, Int.ofNat 107060992628910, Int.ofNat 78329940675543, Int.negSucc 262701386682067, Int.ofNat 390586136420915, Int.negSucc 275189643666535,
    Int.ofNat 152916116127769, Int.ofNat 138476107452422, Int.negSucc 311249765586369, Int.ofNat 260984844438833, Int.negSucc 160184216453563, Int.negSucc 159154776114333, Int.ofNat 285734580090090, Int.negSucc 136475108535106,
    Int.ofNat 6914838127725, Int.ofNat 217285641791048, Int.negSucc 208643006297418, Int.negSucc 132896984104191, Int.ofNat 176680691907822, Int.ofNat 50743930009800, Int.negSucc 75151858560597, Int.negSucc 16408621862568,
    Int.ofNat 17324790386043, Int.ofNat 5916394543665, Int.negSucc 1657949444506, Int.negSucc 1793132184395, Int.negSucc 92728488356, Int.ofNat 261450279579, Int.ofNat 44595748222, Int.ofNat 442272891,
    Int.negSucc 7627244155, Int.negSucc 1235824443, Int.negSucc 143150710, Int.negSucc 6248476, Int.negSucc 521247, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88589320847555, Int.ofNat 199750349170730, Int.negSucc 164499413462369, Int.ofNat 169659058781865, Int.negSucc 123628217505135, Int.ofNat 103657577232700, Int.negSucc 48556022666445, Int.negSucc 4071428804426,
    Int.ofNat 61585298601406, Int.negSucc 146314512438016, Int.ofNat 187994372566875, Int.negSucc 284610334928348, Int.ofNat 278173516369922, Int.negSucc 340472699392447, Int.ofNat 254086411946379, Int.negSucc 227900826218324,
    Int.ofNat 71857667925505, Int.ofNat 50029725563832, Int.negSucc 179183807432734, Int.ofNat 303382338728851, Int.negSucc 262860416509640, Int.ofNat 248124511947862, Int.negSucc 34767872185008, Int.negSucc 114727721948340,
    Int.ofNat 231788803500313, Int.negSucc 293133135542075, Int.ofNat 97638065668103, Int.ofNat 30967051341391, Int.negSucc 199415506422065, Int.ofNat 249604757938209, Int.negSucc 23641766498446, Int.negSucc 88921276463881,
    Int.ofNat 162049394168020, Int.negSucc 136878121011401, Int.negSucc 125256349101133, Int.ofNat 158276907480386, Int.ofNat 54104923213522, Int.negSucc 75603229487925, Int.negSucc 18866873211634, Int.ofNat 18319776160618,
    Int.ofNat 7034680193271, Int.negSucc 1680130530061, Int.negSucc 2152256431504, Int.negSucc 153297607287, Int.ofNat 311720825737, Int.ofNat 59439382073, Int.ofNat 2021574004, Int.negSucc 9673864697,
    Int.negSucc 1617755822, Int.negSucc 192313779, Int.negSucc 8559619, Int.negSucc 732564, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 108088160149920, Int.ofNat 177375413027423, Int.negSucc 224151355652235, Int.ofNat 189565702824912, Int.negSucc 244315256100338, Int.ofNat 207303124473144, Int.negSucc 264277164299960, Int.ofNat 215852705381833,
    Int.negSucc 261336503484030, Int.ofNat 192487687063748, Int.negSucc 205591960193132, Int.ofNat 114336050789661, Int.negSucc 76182645355132, Int.negSucc 19877259586454, Int.ofNat 105797326505854, Int.negSucc 160262605069943,
    Int.ofNat 248038725760337, Int.negSucc 204058842482424, Int.ofNat 219177593458407, Int.negSucc 75552439756226, Int.negSucc 10928369159371, Int.ofNat 133490179600243, Int.negSucc 230102376895029, Int.ofNat 168517010261485,
    Int.negSucc 141590390908743, Int.negSucc 47486689823888, Int.ofNat 153102353352881, Int.negSucc 156022185299427, Int.ofNat 146812401319602, Int.ofNat 55181653159891, Int.negSucc 137940827119028, Int.ofNat 94830712052085,
    Int.negSucc 60070356200067, Int.negSucc 103305535182458, Int.ofNat 125738600420709, Int.ofNat 51249334574593, Int.negSucc 70262104902880, Int.negSucc 19320516896112, Int.ofNat 18258826795414, Int.ofNat 7610222608158,
    Int.negSucc 1628045002361, Int.negSucc 2414595508697, Int.negSucc 211889752795, Int.ofNat 354040339781, Int.ofNat 73685602024, Int.ofNat 3922308830, Int.negSucc 11729295292, Int.negSucc 2021952392,
    Int.negSucc 246686432, Int.negSucc 11196316, Int.negSucc 983177, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 44847374807028, Int.negSucc 118339633511846, Int.ofNat 82669155527686, Int.negSucc 100481334661379, Int.ofNat 60288717627402, Int.negSucc 61674131066894, Int.ofNat 19920725114277, Int.ofNat 1080468606065,
    Int.negSucc 38224214467738, Int.ofNat 83682566552024, Int.negSucc 104017844724961, Int.ofNat 165219519878913, Int.negSucc 150807983322421, Int.ofNat 202956727303343, Int.negSucc 139508052846544, Int.ofNat 148166531082341,
    Int.negSucc 47077469158740, Int.negSucc 4451907834256, Int.ofNat 85516821531471, Int.negSucc 161387020494255, Int.ofNat 142256152493386, Int.negSucc 163664014782778, Int.ofNat 39354303507762, Int.ofNat 24308078028348,
    Int.negSucc 108752535562470, Int.ofNat 165794960561165, Int.negSucc 72472241899351, Int.ofNat 31582220017894, Int.ofNat 84221757321020, Int.negSucc 133231697555716, Int.ofNat 35383610137686, Int.ofNat 1882315252724,
    Int.negSucc 74085822055436, Int.ofNat 86805351837026, Int.ofNat 43389421959510, Int.negSucc 60259729407008, Int.negSucc 17740033493990, Int.ofNat 17187725531529, Int.ofNat 7521935884116, Int.negSucc 1522591282661,
    Int.negSucc 2537216224056, Int.negSucc 258175724871, Int.ofNat 383547021588, Int.ofNat 85347838552, Int.ofNat 5910084636, Int.negSucc 13598607328, Int.negSucc 2413395077, Int.negSucc 302210672,
    Int.negSucc 13987982, Int.negSucc 1260484, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 60918362542496, Int.negSucc 95635305222231, Int.ofNat 126390707944568, Int.negSucc 101569294045026, Int.ofNat 138047151268796, Int.negSucc 110093208152015, Int.ofNat 150216531439576, Int.negSucc 113898822293981,
    Int.ofNat 150824924547248, Int.negSucc 101870080314301, Int.ofNat 123745547897419, Int.negSucc 62843051167765, Int.ofNat 56725496846318, Int.ofNat 4273012196865, Int.negSucc 42111149660774, Int.ofNat 76658511154078,
    Int.negSucc 128126950733839, Int.ofNat 105695902140683, Int.negSucc 131695053031602, Int.ofNat 51442497885980, Int.negSucc 23531799676575, Int.negSucc 52225489019857, Int.ofNat 106587964247807, Int.negSucc 88298134689148,
    Int.ofNat 98651847345761, Int.ofNat 1017866958057, Int.negSucc 47059307939071, Int.ofNat 72452860497053, Int.negSucc 91525746675766, Int.negSucc 4153847042206, Int.ofNat 37911755013152, Int.negSucc 45300906277342,
    Int.ofNat 49585707056006, Int.ofNat 32926911854032, Int.negSucc 47512561235154, Int.negSucc 14623584992010, Int.ofNat 15296498932221, Int.ofNat 6794910490853, Int.negSucc 1386689885059, Int.negSucc 2499368019089,
    Int.negSucc 283699849312, Int.ofNat 396747065502, Int.ofNat 92607468934, Int.ofNat 7691383898, Int.negSucc 15078417267, Int.negSucc 2751452129, Int.negSucc 353666723, Int.negSucc 16695192,
    Int.negSucc 1544093, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23861671756077, Int.ofNat 71940195471527, Int.negSucc 44249845763705, Int.ofNat 62898176044056, Int.negSucc 33204552818890, Int.ofNat 43074653390435, Int.negSucc 13307371744780, Int.ofNat 10531977256686,
    Int.ofNat 15450480380853, Int.negSucc 33435821550428, Int.ofNat 48552287574804, Int.negSucc 79388428113405, Int.ofNat 73836020381737, Int.negSucc 106612149459874, Int.ofNat 72927087861785, Int.negSucc 89279310557973,
    Int.ofNat 33303913816068, Int.negSucc 18835061844881, Int.negSucc 30227886002824, Int.ofNat 67180702307000, Int.negSucc 67283328354286, Int.ofNat 91187747855645, Int.negSucc 32978742111269, Int.ofNat 15493499777892,
    Int.ofNat 37224413181462, Int.negSucc 70907078984832, Int.ofNat 41765298140689, Int.negSucc 39727064939576, Int.negSucc 21912398327173, Int.ofNat 47886124397574, Int.negSucc 22426638272713, Int.ofNat 20110647461767,
    Int.ofNat 22432076823038, Int.negSucc 34172330097822, Int.negSucc 10790564503778, Int.ofNat 12868383426544, Int.ofNat 5591016917665, Int.negSucc 1237894411643, Int.negSucc 2307864624121, Int.negSucc 284317340472,
    Int.ofNat 392164630560, Int.ofNat 94254236210, Int.ofNat 8980284290, Int.negSucc 15992688391, Int.negSucc 2996589311, Int.negSucc 395428279, Int.negSucc 19039712, Int.negSucc 1807719,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28562705398541, Int.ofNat 45604583360804, Int.negSucc 59773484910571, Int.ofNat 48786305114911, Int.negSucc 66801587881226, Int.ofNat 53628805994244, Int.negSucc 75148644939673, Int.ofNat 56781578442413,
    Int.negSucc 79032978991187, Int.ofNat 53048601493349, Int.negSucc 70312676037002, Int.ofNat 36892030338556, Int.negSucc 41749963800581, Int.ofNat 6722661372267, Int.ofNat 5505997564484, Int.negSucc 28857548998171,
    Int.ofNat 53404062174297, Int.negSucc 49014560561803, Int.ofNat 68968637188405, Int.negSucc 33275429489582, Int.ofNat 30286855289008, Int.ofNat 11012641933390, Int.negSucc 34613467138388, Int.ofNat 37963878409377,
    Int.negSucc 53266135602710, Int.ofNat 12392380178194, Int.ofNat 170088386497, Int.negSucc 23526687789398, Int.ofNat 39719081826965, Int.negSucc 7499677619684, Int.ofNat 1047740835382, Int.ofNat 13757304443662,
    Int.negSucc 22090170253949, Int.negSucc 7080385262619, Int.ofNat 10218331337137, Int.ofNat 4156028112067, Int.negSucc 1085388360754, Int.negSucc 1995130619704, Int.negSucc 261292701490, Int.ofNat 370585202342,
    Int.ofNat 89998825596, Int.ofNat 9569929793, Int.negSucc 16226865720, Int.negSucc 3117880156, Int.negSucc 422453689, Int.negSucc 20749968, Int.negSucc 2022924, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14024669595454, Int.negSucc 43401546418576, Int.ofNat 26550827418626, Int.negSucc 39583929773030, Int.ofNat 21720588804176, Int.negSucc 30944578062444, Int.ofNat 12803182340427, Int.negSucc 16125389353376,
    Int.negSucc 557958187033, Int.ofNat 5075210523714, Int.negSucc 16884088480068, Int.ofNat 29366707060889, Int.negSucc 31323919781520, Int.ofNat 48014821883561, Int.negSucc 35753120886428, Int.ofNat 48434396724768,
    Int.negSucc 23145493564761, Int.ofNat 22936430742671, Int.ofNat 3506651410774, Int.negSucc 17641977684985, Int.ofNat 25546217185390, Int.negSucc 41056390280541, Int.ofNat 21058608991087, Int.negSucc 21307123991424,
    Int.negSucc 5339672680223, Int.ofNat 19213213349169, Int.negSucc 17081729520209, Int.ofNat 24006933576438, Int.ofNat 318816394757, Int.negSucc 8168832659320, Int.ofNat 7654464452364, Int.negSucc 12459200969066,
    Int.negSucc 4093934211368, Int.ofNat 7636354158475, Int.ofNat 2745350070556, Int.negSucc 931767632620, Int.negSucc 1610661777239, Int.negSucc 220662333669, Int.ofNat 334847563048, Int.ofNat 80550633832,
    Int.ofNat 9385021946, Int.negSucc 15751277228, Int.negSucc 3099370256, Int.negSucc 431277553, Int.negSucc 21612141, Int.negSucc 2164058, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10316393410806, Int.negSucc 17705817268380, Int.ofNat 22138373268106, Int.negSucc 19578609873925, Int.ofNat 26312236472800, Int.negSucc 22723900017558, Int.ofNat 31954123430303, Int.negSucc 25760105504574,
    Int.ofNat 36630704902748, Int.negSucc 26398334926439, Int.ofNat 36577835585025, Int.negSucc 21877513438979, Int.ofNat 27747615565689, Int.negSucc 10563054001020, Int.ofNat 8794208619544, Int.ofNat 5366206591564,
    Int.negSucc 14771715124052, Int.ofNat 18217398291328, Int.negSucc 29487282125820, Int.ofNat 18239125243617, Int.negSucc 22220168602427, Int.ofNat 3839831941278, Int.ofNat 3197768804788, Int.negSucc 10945704373937,
    Int.ofNat 20523460868017, Int.negSucc 9090758165913, Int.ofNat 9290829723866, Int.ofNat 3260880015814, Int.negSucc 10182670519293, Int.ofNat 3931411883617, Int.negSucc 5709139465630, Int.negSucc 2075111822919,
    Int.ofNat 5345747439069, Int.ofNat 1557138345090, Int.negSucc 777469086093, Int.negSucc 1208871127689, Int.negSucc 171179895895, Int.ofNat 289257248322, Int.ofNat 67433218275, Int.ofNat 8497479013,
    Int.negSucc 14627251909, Int.negSucc 2943500291, Int.negSucc 420735757, Int.negSucc 21513775, Int.negSucc 2213241, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8424328535459, Int.ofNat 24729824541173, Int.negSucc 16356502808352, Int.ofNat 23546800880649, Int.negSucc 14691041312834, Int.ofNat 20623792370162, Int.negSucc 11372975681693, Int.ofNat 15072538172413,
    Int.negSucc 5938236917328, Int.ofNat 6249303475085, Int.ofNat 1474613850075, Int.negSucc 5236737057203, Int.ofNat 9373006812292, Int.negSucc 16415798668818, Int.ofNat 14586361303567, Int.negSucc 21916326689889,
    Int.ofNat 13451676293525, Int.negSucc 16699872118297, Int.ofNat 5080786137004, Int.negSucc 1683450818998, Int.negSucc 5406120599000, Int.ofNat 12604894396185, Int.negSucc 9067000591536, Int.ofNat 12900533706767,
    Int.negSucc 2975017850342, Int.negSucc 168027376736, Int.ofNat 3578503224424, Int.negSucc 8245728185878, Int.ofNat 1909372947491, Int.negSucc 1626980957599, Int.negSucc 948186173950, Int.ofNat 3481075138664,
    Int.ofNat 694909914761, Int.negSucc 624767510892, Int.negSucc 837251646359, Int.negSucc 121702870180, Int.ofNat 238780678775, Int.ofNat 52601281661, Int.ofNat 7100806817, Int.negSucc 12994229913,
    Int.negSucc 2670581137, Int.negSucc 392215966, Int.negSucc 20467699, Int.negSucc 2164058, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1587091399549, Int.ofNat 3539865758258, Int.negSucc 3956789849223, Int.ofNat 4599549904332, Int.negSucc 6219674988378, Int.ofNat 6546151708590, Int.negSucc 9620050001396, Int.ofNat 8928010785742,
    Int.negSucc 13335782034017, Int.ofNat 10880653909764, Int.negSucc 15873642702044, Int.ofNat 11152729622148, Int.negSucc 15247617734435, Int.ofNat 8565855432865, Int.negSucc 9947941493066, Int.ofNat 3034873993537,
    Int.negSucc 704772503936, Int.negSucc 3376697990894, Int.ofNat 8201237979493, Int.negSucc 6831592230946, Int.ofNat 10631335172499, Int.negSucc 4758220056004, Int.ofNat 4383898829590, Int.ofNat 440274433009,
    Int.negSucc 4033058035683, Int.ofNat 2841671366848, Int.negSucc 5068628329752, Int.ofNat 873425714616, Int.ofNat 390505853415, Int.negSucc 454229899018, Int.ofNat 2086564275244, Int.ofNat 166564971809,
    Int.negSucc 479209097584, Int.negSucc 528198181901, Int.negSucc 78996154143, Int.ofNat 188213928444, Int.ofNat 37987194788, Int.ofNat 5453715194, Int.negSucc 11041575326, Int.negSucc 2314475755,
    Int.negSucc 349359672, Int.negSucc 18609303, Int.negSucc 2022924, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 4299979077893, Int.negSucc 11934055075938, Int.ofNat 8553047452949, Int.negSucc 11855598691343, Int.ofNat 8316246056474, Int.negSucc 11427268800689, Int.ofNat 7621663884095, Int.negSucc 10157277142101,
    Int.ofNat 6113413591101, Int.negSucc 7500688420242, Int.ofNat 3544873161292, Int.negSucc 3223627232424, Int.ofNat 99262311726, Int.ofNat 2069554335229, Int.negSucc 3315122157816, Int.ofNat 6589091643223,
    Int.negSucc 5178703797281, Int.ofNat 7882368055761, Int.negSucc 4279732026868, Int.ofNat 4689048873672, Int.negSucc 1132754419904, Int.negSucc 921650945757, Int.ofNat 1693755949521, Int.negSucc 4132171455806,
    Int.ofNat 1880742889465, Int.negSucc 2292413939530, Int.ofNat 323640981177, Int.ofNat 1064969757174, Int.negSucc 302512146001, Int.ofNat 1131786472722, Int.negSucc 88533977104, Int.negSucc 348272556184,
    Int.negSucc 296119505090, Int.negSucc 46614285879, Int.ofNat 141501601945, Int.ofNat 25116513108, Int.ofNat 3813493562, Int.negSucc 8972893415, Int.negSucc 1915746593, Int.negSucc 297303518,
    Int.negSucc 16167941, Int.negSucc 1807719, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1447567543262, Int.ofNat 1905196630525, Int.negSucc 2571423328233, Int.ofNat 1436621200170, Int.negSucc 1594000448212, Int.ofNat 506857470363, Int.ofNat 17828569451, Int.negSucc 817593593639,
    Int.ofNat 2111871342061, Int.negSucc 2324917727123, Int.ofNat 4265246084016, Int.negSucc 3591087758875, Int.ofNat 5723600441795, Int.negSucc 4036400025382, Int.ofNat 5598697817080, Int.negSucc 3212526128499,
    Int.ofNat 3452997145027, Int.negSucc 1269167636243, Int.ofNat 39657534212, Int.ofNat 795190898460, Int.negSucc 2619489561836, Int.ofNat 1678655587273, Int.negSucc 2657983097726, Int.ofNat 1037429345784,
    Int.negSucc 529969723237, Int.ofNat 8688848311, Int.ofNat 1031330111027, Int.negSucc 272877073105, Int.ofNat 538171691003, Int.negSucc 161148443820, Int.negSucc 238632200213, Int.negSucc 139483011453,
    Int.negSucc 24987484787, Int.ofNat 101322218631, Int.ofNat 14890780679, Int.ofNat 2380737729, Int.negSucc 6972029141, Int.negSucc 1514168995, Int.negSucc 241676620, Int.negSucc 13420764,
    Int.negSucc 1544093, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1312980143561, Int.ofNat 3681398932908, Int.negSucc 2702979788918, Int.ofNat 3887822801728, Int.negSucc 2898598891105, Int.ofNat 4201243193805, Int.negSucc 3105038894495, Int.ofNat 4418952217254,
    Int.negSucc 3147556878339, Int.ofNat 4254587316274, Int.negSucc 2822678200779, Int.ofNat 3426918144906, Int.negSucc 1995795834975, Int.ofNat 1847102000840, Int.negSucc 746622302252, Int.negSucc 155066278573,
    Int.ofNat 535521303884, Int.negSucc 1779003906611, Int.ofNat 1278066483800, Int.negSucc 2150860954427, Int.ofNat 1141587460803, Int.negSucc 1124178466726, Int.ofNat 419466238350, Int.ofNat 278893409758,
    Int.negSucc 162696323342, Int.ofNat 735816659955, Int.negSucc 248673702899, Int.ofNat 208045953094, Int.negSucc 138505944483, Int.negSucc 153819831533, Int.negSucc 45987592987, Int.negSucc 12362767891,
    Int.ofNat 68977638629, Int.ofNat 7565474315, Int.ofNat 1269770278, Int.negSucc 5178341462, Int.negSucc 1142489253, Int.negSucc 187621692, Int.negSucc 10641702, Int.negSucc 1260484,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1388399084297, Int.negSucc 2100087571924, Int.ofNat 2702602240004, Int.negSucc 1993558949747, Int.ofNat 2459789740671, Int.negSucc 1753783989135, Int.ofNat 1999449535332, Int.negSucc 1344446394535,
    Int.ofNat 1281070766847, Int.negSucc 754549000376, Int.ofNat 334068519701, Int.negSucc 44177697169, Int.negSucc 676809089811, Int.ofNat 625477246125, Int.negSucc 1438704552744, Int.ofNat 1024677903596,
    Int.negSucc 1607453668742, Int.ofNat 982175082401, Int.negSucc 1066779852726, Int.ofNat 550917001128, Int.negSucc 155475845753, Int.ofNat 39474914535, Int.ofNat 469843254772, Int.negSucc 223446331557,
    Int.ofNat 426950401295, Int.negSucc 197239923680, Int.ofNat 48588245954, Int.negSucc 84584694283, Int.negSucc 93412396601, Int.ofNat 1418175879, Int.negSucc 6036884349, Int.ofNat 44548269703,
    Int.ofNat 2883852634, Int.ofNat 507775301, Int.negSucc 3675202007, Int.negSucc 822696486, Int.negSucc 139068949, Int.negSucc 8058391, Int.negSucc 983177, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 101493170445, Int.ofNat 54539260670, Int.negSucc 149876394482, Int.negSucc 85859039194, Int.ofNat 4085210923, Int.negSucc 348765515436, Int.ofNat 238889650977, Int.negSucc 688348863215,
    Int.ofNat 510841740409, Int.negSucc 1018566038380, Int.ofNat 746851200504, Int.negSucc 1215300986826, Int.ofNat 855535862637, Int.negSucc 1153933806751, Int.ofNat 765936388806, Int.negSucc 788931466080,
    Int.ofNat 484528962906, Int.negSucc 236243551802, Int.ofNat 126369672449, Int.ofNat 235535902679, Int.negSucc 136803585551, Int.ofNat 378461888256, Int.negSucc 204786607289, Int.ofNat 202534569545,
    Int.negSucc 129950928321, Int.negSucc 13763515091, Int.negSucc 35266172731, Int.negSucc 53795064635, Int.ofNat 19532636038, Int.negSucc 3389007770, Int.ofNat 27222457725, Int.ofNat 289004901,
    Int.ofNat 55618681, Int.negSucc 2491488129, Int.negSucc 565173683, Int.negSucc 98387192, Int.negSucc 5825843, Int.negSucc 732564, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 448694063434, Int.ofNat 631802830411, Int.negSucc 907840546440, Int.ofNat 653236264456, Int.negSucc 929218163908, Int.ofNat 681749731288, Int.negSucc 932985293862, Int.ofNat 690643588175,
    Int.negSucc 878157923866, Int.ofNat 647314246247, Int.negSucc 726299592316, Int.ofNat 526805672507, Int.negSucc 466873478366, Int.ofNat 330855726046, Int.negSucc 143752034576, Int.ofNat 101739799593,
    Int.ofNat 141496072047, Int.negSucc 86982424958, Int.ofNat 276106237728, Int.negSucc 171426294158, Int.ofNat 223063845898, Int.negSucc 145886636915, Int.ofNat 72722909668, Int.negSucc 67885390845,
    Int.negSucc 28856580888, Int.negSucc 3652377462, Int.negSucc 29777386367, Int.ofNat 21860202595, Int.negSucc 2462958480, Int.ofNat 15688599083, Int.negSucc 865622968, Int.negSucc 161748900,
    Int.negSucc 1612591503, Int.negSucc 370253995, Int.negSucc 66412153, Int.negSucc 4019658, Int.negSucc 521247, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 234712553078, Int.negSucc 533174531762, Int.ofNat 459112464611, Int.negSucc 500104075926, Int.ofNat 425967345653, Int.negSucc 429978950811, Int.ofNat 364910736035, Int.negSucc 319119625808,
    Int.ofNat 272462881435, Int.negSucc 171892355167, Int.ofNat 153124777245, Int.negSucc 8836363587, Int.ofNat 24636007438, Int.ofNat 131378851731, Int.negSucc 83097604660, Int.ofNat 204114573708,
    Int.negSucc 139665558989, Int.ofNat 186021316350, Int.negSucc 133139571240, Int.ofNat 100714707605, Int.negSucc 81924939427, Int.ofNat 12130836609, Int.negSucc 24040169753, Int.negSucc 25577365199,
    Int.ofNat 10746904119, Int.negSucc 16183099739, Int.ofNat 17563701757, Int.negSucc 2102244729, Int.ofNat 8491851864, Int.negSucc 1161602573, Int.negSucc 226808482, Int.negSucc 995979466,
    Int.negSucc 231200297, Int.negSucc 42753552, Int.negSucc 2645832, Int.negSucc 354054, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 91648837473, Int.ofNat 218816899382, Int.negSucc 165738949952, Int.ofNat 188750058881, Int.negSucc 115032713988, Int.ofNat 131378993631, Int.negSucc 38001214404, Int.ofNat 53693245909,
    Int.ofNat 51771836489, Int.negSucc 31398489120, Int.ofNat 133417703128, Int.negSucc 105399352404, Int.ofNat 182802281690, Int.negSucc 148809435412, Int.ofNat 182646245264, Int.negSucc 149917201977,
    Int.ofNat 135009560259, Int.negSucc 113212796686, Int.ofNat 65738585442, Int.negSucc 59573747118, Int.ofNat 10831368568, Int.negSucc 14441763100, Int.negSucc 9962752270, Int.ofNat 8028749113,
    Int.negSucc 6718442540, Int.ofNat 10431348347, Int.negSucc 1313938105, Int.ofNat 4250397257, Int.negSucc 896433737, Int.negSucc 176652563, Int.negSucc 578650655, Int.negSucc 137063851,
    Int.negSucc 26152667, Int.negSucc 1660640, Int.negSucc 229480, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r0_e0_M : List (List Int) := c2_LHB_2_r0_e0_p0 ++ c2_LHB_2_r0_e0_p1 ++ c2_LHB_2_r0_e0_p2 ++ c2_LHB_2_r0_e0_p3 ++ c2_LHB_2_r0_e0_p4 ++ c2_LHB_2_r0_e0_p5 ++ c2_LHB_2_r0_e0_p6
private def c2_LHB_2_r0_e0 : List (List Int) × Nat := (c2_LHB_2_r0_e0_M, 1629749818277403)
private def c2_LHB_2_r0 : List (List (List Int) × Nat) := [c2_LHB_2_r0_e0]

private def c2_LHB_2_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 119572843958321978060, Int.negSucc 202669924963869112903, Int.ofNat 116364479944561798846, Int.negSucc 30286815892864631185, Int.negSucc 17475416437556025137, Int.ofNat 23309006539123419818, Int.negSucc 8865798629659054084, Int.negSucc 3522496891566800767,
    Int.ofNat 5925596957592355731, Int.negSucc 2392024955509124372, Int.negSucc 999524674292228446, Int.ofNat 1960497393798184862, Int.negSucc 1384414732398375586, Int.ofNat 629168446412882637, Int.negSucc 216464014683835351, Int.ofNat 67984639339301754,
    Int.negSucc 20546852648026396, Int.ofNat 3315332609568452, Int.ofNat 1077313242320404, Int.negSucc 389115696292413, Int.negSucc 361287678131152, Int.ofNat 195588107362442, Int.ofNat 90201762867822, Int.negSucc 93417808293527,
    Int.negSucc 9015155885205, Int.ofNat 24362707668000, Int.ofNat 9475251160065, Int.negSucc 15523747809463, Int.negSucc 10400146181368, Int.ofNat 23593555143088, Int.negSucc 7203647931791, Int.negSucc 11341628706030,
    Int.ofNat 19019114276278, Int.negSucc 5302813426823, Int.negSucc 11662076563926, Int.ofNat 10474376219677, Int.negSucc 4496738428473, Int.negSucc 9227236879400, Int.ofNat 14466662858602, Int.ofNat 8164576854938,
    Int.negSucc 14279811500614, Int.negSucc 7415832723073, Int.ofNat 8964630829379, Int.ofNat 5803915831492, Int.negSucc 3899168729032, Int.negSucc 3668614537169, Int.ofNat 1033880053340, Int.ofNat 1850492722587,
    Int.ofNat 30026621175, Int.negSucc 708860256900, Int.negSucc 202829110428, Int.ofNat 168199025278, Int.ofNat 112390495567, Int.negSucc 2662794343, Int.negSucc 32220990325, Int.negSucc 13103845031,
    Int.ofNat 3562722285, Int.ofNat 4112428920, Int.ofNat 1314177036, Int.negSucc 148609979, Int.negSucc 356300131, Int.negSucc 96247822, Int.negSucc 14184182, Int.ofNat 21740148,
    Int.ofNat 8677792, Int.ofNat 3998428, Int.ofNat 617929, Int.ofNat 108883, Int.negSucc 29908, Int.negSucc 12243, Int.negSucc 4756, Int.negSucc 1019,
    Int.negSucc 215, Int.negSucc 33, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 128979622525668560172, Int.ofNat 208129562984804649506, Int.negSucc 93339001999737265601, Int.negSucc 12826761904641363886, Int.ofNat 58358085309319951961, Int.negSucc 45253435024192573548, Int.ofNat 11237614422561843082, Int.ofNat 10292586872932770455,
    Int.negSucc 11708602786719904007, Int.ofNat 3642045856961201311, Int.ofNat 2664024626958019632, Int.negSucc 3983437052230506379, Int.ofNat 2605105253281242526, Int.negSucc 1122844095578471676, Int.ofNat 371822723072846470, Int.negSucc 115921389105646948,
    Int.ofNat 34888687549857846, Int.negSucc 4655629786104606, Int.negSucc 2518541328427236, Int.ofNat 730799998638423, Int.ofNat 707237823957851, Int.negSucc 314438170682416, Int.negSucc 211262737425773, Int.ofNat 149357574106115,
    Int.ofNat 78408574844083, Int.negSucc 110691443979795, Int.ofNat 5509214005951, Int.ofNat 43110044318450, Int.negSucc 29671198599326, Int.ofNat 12504443546597, Int.negSucc 265232818197, Int.negSucc 4590673942555,
    Int.ofNat 24527020720081, Int.negSucc 21906430620988, Int.negSucc 12981922475622, Int.ofNat 28620108337064, Int.negSucc 15905863673942, Int.negSucc 23359182765241, Int.ofNat 33320264069465, Int.ofNat 19041124295682,
    Int.negSucc 31328289638846, Int.negSucc 16049307368450, Int.ofNat 19631196262578, Int.ofNat 11984289193971, Int.negSucc 8762615702452, Int.negSucc 7329307967119, Int.ofNat 2531074396114, Int.ofNat 3576124689912,
    Int.negSucc 91903081413, Int.negSucc 1318674749525, Int.negSucc 400023884348, Int.ofNat 305277058345, Int.ofNat 244510789269, Int.negSucc 9804562441, Int.negSucc 68554417634, Int.negSucc 22154841010,
    Int.ofNat 5486144537, Int.ofNat 8698294403, Int.ofNat 2633483421, Int.negSucc 478224846, Int.negSucc 571702619, Int.negSucc 274281773, Int.ofNat 14178215, Int.ofNat 26252380,
    Int.ofNat 23534858, Int.ofNat 5922397, Int.ofNat 1773710, Int.ofNat 70713, Int.negSucc 28793, Int.negSucc 30720, Int.negSucc 8272, Int.negSucc 2194,
    Int.negSucc 395, Int.negSucc 69, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 84845416543617972312, Int.ofNat 169463052119625798229, Int.negSucc 160610474071326897416, Int.ofNat 129784357341720765328, Int.negSucc 77962080650881680607, Int.ofNat 24325977600384807663, Int.ofNat 9727577849953746693, Int.negSucc 17827168867857360650,
    Int.ofNat 9905940677177400077, Int.negSucc 51216789782135896, Int.negSucc 4394650400284260277, Int.ofNat 3980262184765346095, Int.negSucc 2070175814123861684, Int.ofNat 735070239299159691, Int.negSucc 208912813146755616, Int.ofNat 64922452337430499,
    Int.negSucc 19101822039893337, Int.negSucc 314204753643316, Int.ofNat 3164724050263465, Int.negSucc 287244016496758, Int.negSucc 885569553559874, Int.ofNat 260700976402732, Int.ofNat 248840040321509, Int.negSucc 153019248672021,
    Int.negSucc 49516106274363, Int.ofNat 41414233905328, Int.ofNat 33849574918263, Int.negSucc 32181200453286, Int.negSucc 25780499771623, Int.ofNat 48994659771112, Int.negSucc 13217958106252, Int.negSucc 22775548293982,
    Int.ofNat 36578567805204, Int.negSucc 11019430026708, Int.negSucc 21280073756585, Int.ofNat 20372222191710, Int.negSucc 10786681190460, Int.negSucc 16818650707108, Int.ofNat 30249562208077, Int.ofNat 14488021435564,
    Int.negSucc 29535124105534, Int.negSucc 13479712101198, Int.ofNat 18634682992466, Int.ofNat 10885505504538, Int.negSucc 8245658675902, Int.negSucc 7054533904729, Int.ofNat 2301948167432, Int.ofNat 3632086549628,
    Int.negSucc 37257026813, Int.negSucc 1420792557528, Int.negSucc 375782519830, Int.ofNat 349312366935, Int.ofNat 219234075705, Int.negSucc 11682332875, Int.negSucc 64512692794, Int.negSucc 24816531897,
    Int.ofNat 7612475336, Int.ofNat 8203660794, Int.ofNat 2458854750, Int.negSucc 349243988, Int.negSucc 707547565, Int.negSucc 184503352, Int.negSucc 22479777, Int.ofNat 43051556,
    Int.ofNat 17274702, Int.ofNat 7575279, Int.ofNat 1176400, Int.ofNat 183299, Int.negSucc 59237, Int.negSucc 24620, Int.negSucc 9017, Int.negSucc 1943,
    Int.negSucc 398, Int.negSucc 62, Int.negSucc 9, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 188873846868054372124, Int.negSucc 339432262014832232909, Int.ofNat 240482389793855680158, Int.negSucc 120536357611646174775, Int.ofNat 22275548279087614046, Int.ofNat 29652395554170714805, Int.negSucc 37298133920831095938, Int.ofNat 21151203169323809592,
    Int.negSucc 3097367519434383340, Int.negSucc 5857650956762131654, Int.ofNat 6269069371022067616, Int.negSucc 3408756834992101314, Int.ofNat 1095153616241806438, Int.negSucc 170055211057149308, Int.ofNat 4204409645846556, Int.negSucc 6912364543101482,
    Int.ofNat 664931089122050, Int.ofNat 6218630673173873, Int.negSucc 3524145437858798, Int.negSucc 399707420158592, Int.ofNat 952423770190345, Int.negSucc 21904418948637, Int.negSucc 336115646340012, Int.ofNat 76625187069880,
    Int.ofNat 134198554670205, Int.negSucc 93376380806008, Int.negSucc 17881639479713, Int.ofNat 37618185298377, Int.negSucc 15993577594968, Int.ofNat 11996467337391, Int.negSucc 8631591382037, Int.ofNat 320635575959,
    Int.ofNat 27088817554990, Int.negSucc 26752503953544, Int.negSucc 12256150180558, Int.ofNat 30096072233233, Int.negSucc 17211898748664, Int.negSucc 21667742838675, Int.ofNat 34475606958277, Int.ofNat 16283434545871,
    Int.negSucc 32450368549797, Int.negSucc 13876640681837, Int.ofNat 20666147614994, Int.ofNat 10831242677882, Int.negSucc 9538478989792, Int.negSucc 6908829347172, Int.ofNat 2993839843256, Int.ofNat 3495712615614,
    Int.negSucc 310397756446, Int.negSucc 1336328756390, Int.negSucc 323693289907, Int.ofNat 327363718176, Int.ofNat 229231087402, Int.negSucc 19508956092, Int.negSucc 69213383214, Int.negSucc 19611899096,
    Int.ofNat 6768052665, Int.ofNat 8448248263, Int.ofNat 2360591117, Int.negSucc 587204324, Int.negSucc 568518285, Int.negSucc 248582205, Int.ofNat 19300350, Int.ofNat 28574191,
    Int.ofNat 21952791, Int.ofNat 5600976, Int.ofNat 1497170, Int.ofNat 49854, Int.negSucc 38545, Int.negSucc 28402, Int.negSucc 7794, Int.negSucc 1924,
    Int.negSucc 349, Int.negSucc 58, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 109486331297506366566, Int.ofNat 177044020366159471489, Int.negSucc 76479404447500243358, Int.negSucc 25899037830816772995, Int.ofNat 81944614609833557473, Int.negSucc 80700867037746363218, Int.ofNat 45570340192075054186, Int.negSucc 9117009673846899248,
    Int.negSucc 9987727643391688118, Int.ofNat 12022386299981657455, Int.negSucc 6616989598185547924, Int.ofNat 1735473928166882292, Int.ofNat 248910368771709539, Int.negSucc 410221247176526788, Int.ofNat 157450043072705877, Int.negSucc 32376367099784017,
    Int.ofNat 14327392156719183, Int.negSucc 10864333449261008, Int.ofNat 2701084179907066, Int.ofNat 1572525677477796, Int.negSucc 1027797649905402, Int.negSucc 223249350199619, Int.ofNat 372801958281172, Int.negSucc 11465093920787,
    Int.negSucc 125538285639077, Int.ofNat 3100966915259, Int.ofNat 74562844944655, Int.negSucc 28618149846209, Int.negSucc 40219228333821, Int.ofNat 50951273446425, Int.negSucc 8800717379438, Int.negSucc 21471433242834,
    Int.ofNat 31000007224959, Int.negSucc 12695735860938, Int.negSucc 14394494376192, Int.ofNat 18629698246790, Int.negSucc 16265260926472, Int.negSucc 11813164519450, Int.ofNat 33912939889815, Int.ofNat 8848567894455,
    Int.negSucc 32128246055773, Int.negSucc 9295406305929, Int.ofNat 20532987617302, Int.ofNat 8603695088360, Int.negSucc 9490257377414, Int.negSucc 6126637365220, Int.ofNat 2976243335626, Int.ofNat 3381516590032,
    Int.negSucc 326700780847, Int.negSucc 1411132583865, Int.negSucc 283615617815, Int.ofNat 382259317002, Int.ofNat 200889058401, Int.negSucc 29855762828, Int.negSucc 64104578530, Int.negSucc 20522184508,
    Int.ofNat 8924509747, Int.ofNat 8053996991, Int.ofNat 1961148517, Int.negSucc 492516035, Int.negSucc 685411414, Int.negSucc 160426815, Int.negSucc 6050614, Int.ofNat 41529177,
    Int.ofNat 16866627, Int.ofNat 6390226, Int.ofNat 1004509, Int.ofNat 94032, Int.negSucc 57146, Int.negSucc 24427, Int.negSucc 7658, Int.negSucc 1673,
    Int.negSucc 315, Int.negSucc 49, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 35322827290329327048, Int.ofNat 90922452591690414511, Int.negSucc 132110420919225526978, Int.ofNat 153715841646602320859, Int.negSucc 131039056907381167021, Int.ofNat 74475492894575898406, Int.negSucc 16321412587985151859, Int.negSucc 17471642649620978428,
    Int.ofNat 23256209753256067484, Int.negSucc 13977191379087746908, Int.ofNat 3837731207369973750, Int.ofNat 1016183087535977485, Int.negSucc 1578188619057693235, Int.ofNat 772220887596465012, Int.negSucc 203907725615628543, Int.ofNat 42206974114554200,
    Int.negSucc 24400398189667611, Int.ofNat 12856424490084372, Int.negSucc 341193376000782, Int.negSucc 2769543994815466, Int.ofNat 683488409737514, Int.ofNat 672803965171436, Int.negSucc 402987541870984, Int.negSucc 132366916271823,
    Int.ofNat 199088532719438, Int.negSucc 27209303231185, Int.negSucc 54618234567588, Int.ofNat 12939051631193, Int.ofNat 10823853843701, Int.ofNat 15964561496484, Int.negSucc 25897672007823, Int.ofNat 7740534747263,
    Int.ofNat 32346509630563, Int.negSucc 34338696406491, Int.negSucc 11191014181181, Int.ofNat 31288158181365, Int.negSucc 18837261900846, Int.negSucc 17098471850784, Int.ofNat 35528308667029, Int.ofNat 10023968067901,
    Int.negSucc 33633247135992, Int.negSucc 9047795240644, Int.ofNat 22075254268512, Int.ofNat 8217111740963, Int.negSucc 10774148613689, Int.negSucc 5894567192652, Int.ofNat 3805411059884, Int.ofNat 3254299686237,
    Int.negSucc 721523348527, Int.negSucc 1342134959681, Int.negSucc 169973302852, Int.ofNat 363600535476, Int.ofNat 194608398019, Int.negSucc 37596981344, Int.negSucc 68761089966, Int.negSucc 14504277155,
    Int.ofNat 9009611151, Int.ofNat 7832443132, Int.ofNat 1809961655, Int.negSucc 767508862, Int.negSucc 551692930, Int.negSucc 197700688, Int.ofNat 28098489, Int.ofNat 31999603,
    Int.ofNat 18897723, Int.ofNat 4936463, Int.ofNat 1023861, Int.ofNat 14051, Int.negSucc 51647, Int.negSucc 24117, Int.negSucc 6771, Int.negSucc 1468,
    Int.negSucc 267, Int.negSucc 40, Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 98337215108732727395, Int.negSucc 194619517829226943909, Int.ofNat 180078986134852316097, Int.negSucc 139584490008042747885, Int.ofNat 75297324763065512194, Int.negSucc 9687355845531430597, Int.negSucc 31561588003018034741, Int.ofNat 39618911936676044365,
    Int.negSucc 25793192972996506539, Int.ofNat 8319853706785256951, Int.ofNat 1724299533896348028, Int.negSucc 3771085908697035554, Int.ofNat 2263847710265600705, Int.negSucc 739320085556650558, Int.ofNat 133665832572664081, Int.negSucc 38317304970252666,
    Int.ofNat 32419771635805724, Int.negSucc 11062344621961824, Int.negSucc 3617714189127761, Int.ofNat 3677175158713216, Int.ofNat 4475844391886, Int.negSucc 1028293776466897, Int.ofNat 248961466547460, Int.ofNat 289589431846212,
    Int.negSucc 162318102823645, Int.negSucc 99943599138401, Int.ofNat 116904546912910, Int.negSucc 2149893563014, Int.negSucc 57863040877147, Int.ofNat 42635813002988, Int.negSucc 421712772423, Int.negSucc 13766581974025,
    Int.ofNat 18675180937610, Int.negSucc 17152229701141, Int.negSucc 1114411850559, Int.ofNat 15966475556692, Int.negSucc 25241241343502, Int.negSucc 3497894267986, Int.ofNat 38773918095636, Int.negSucc 612296208469,
    Int.negSucc 35166930030889, Int.negSucc 2118527126482, Int.ofNat 22868803489320, Int.ofNat 4539543414177, Int.negSucc 11183248457209, Int.negSucc 4365858182394, Int.ofNat 3978099578545, Int.ofNat 2834196778986,
    Int.negSucc 789670092874, Int.negSucc 1335151773162, Int.negSucc 125043831399, Int.ofNat 417414739582, Int.ofNat 165443856622, Int.negSucc 56582791135, Int.negSucc 61472483626, Int.negSucc 13162325149,
    Int.ofNat 10607038156, Int.ofNat 7545451585, Int.ofNat 1180066755, Int.negSucc 686950603, Int.negSucc 628651490, Int.negSucc 120868480, Int.ofNat 17152371, Int.ofNat 38318799,
    Int.ofNat 15737387, Int.ofNat 4672747, Int.ofNat 744136, Int.negSucc 14016, Int.negSucc 52636, Int.negSucc 22658, Int.negSucc 5764, Int.negSucc 1269,
    Int.negSucc 210, Int.negSucc 32, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 55272006154858833707, Int.ofNat 100558816854517367526, Int.negSucc 70459436017609587652, Int.ofNat 24339235972118233250, Int.ofNat 23687868971755261058, Int.negSucc 54366380714639187795, Int.ofNat 57036404323552073301, Int.negSucc 37823385035127411356,
    Int.ofNat 13422224766973062678, Int.ofNat 2497400476853721043, Int.negSucc 6969865868900037200, Int.ofNat 4896666372479359041, Int.negSucc 1905916630366197311, Int.ofNat 377154374431796657, Int.negSucc 38197528674362318, Int.ofNat 48768370861411866,
    Int.negSucc 37906369922494364, Int.ofNat 3876460279263595, Int.ofNat 8237203022207707, Int.negSucc 3323979929861900, Int.negSucc 1307229619875433, Int.ofNat 1352395798517524, Int.negSucc 6215280481875, Int.negSucc 453884602353433,
    Int.ofNat 139780818040267, Int.ofNat 113424521982786, Int.negSucc 64454191979027, Int.negSucc 49144195795899, Int.ofNat 40096308723568, Int.ofNat 33080132054645, Int.negSucc 48533772342704, Int.ofNat 11863263559867,
    Int.ofNat 38670821583385, Int.negSucc 39357270589446, Int.negSucc 9931733319864, Int.ofNat 28252158090628, Int.negSucc 19022312286632, Int.negSucc 7425407011829, Int.ofNat 34053881674139, Int.negSucc 880095011167,
    Int.negSucc 32765329902382, Int.negSucc 881158804005, Int.ofNat 22493393675330, Int.ofNat 3682147713878, Int.negSucc 11780805872769, Int.negSucc 4000953598932, Int.ofNat 4694768996210, Int.ofNat 2706255128483,
    Int.negSucc 1249620254181, Int.negSucc 1278144668077, Int.ofNat 53273062127, Int.ofNat 396910615241, Int.ofNat 135384892446, Int.negSucc 60716978201, Int.negSucc 64054035265, Int.negSucc 7034328206,
    Int.ofNat 11511034853, Int.ofNat 6678051734, Int.ofNat 1004377498, Int.negSucc 947780158, Int.negSucc 504422727, Int.negSucc 125131273, Int.ofNat 37687635, Int.ofNat 34468585,
    Int.ofNat 14655480, Int.ofNat 3939354, Int.ofNat 488826, Int.negSucc 25354, Int.negSucc 59292, Int.negSucc 18530, Int.negSucc 5232, Int.negSucc 958,
    Int.negSucc 173, Int.negSucc 22, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_2_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 13753417881818130689, Int.ofNat 33443507831745047700, Int.negSucc 48862752743399670270, Int.ofNat 66215493351769596447, Int.negSucc 74469416786446611367, Int.ofNat 65653261560475008257, Int.negSucc 41773520856699995515, Int.ofNat 14246159850393271012,
    Int.ofNat 4799666131585888533, Int.negSucc 10993545099436269465, Int.ofNat 8405839518925723123, Int.negSucc 3723447849084327793, Int.ofNat 841803482517556942, Int.negSucc 14188693540443987, Int.ofNat 30664626657748650, Int.negSucc 78472104028400208,
    Int.ofNat 31996963186399230, Int.ofNat 9032981614326550, Int.negSucc 11301995185648961, Int.ofNat 1166110516440340, Int.ofNat 2689376931561576, Int.negSucc 1154050237149826, Int.negSucc 505121120541744, Int.ofNat 572479767550501,
    Int.ofNat 4939938512472, Int.negSucc 250088097611237, Int.ofNat 95525842233866, Int.ofNat 58546911888911, Int.negSucc 55645383055787, Int.ofNat 10974242168739, Int.ofNat 7156156801014, Int.ofNat 7695244695917,
    Int.negSucc 983272009902, Int.negSucc 26914516220213, Int.ofNat 18404805986058, Int.ofNat 13477939098891, Int.negSucc 35687923456134, Int.ofNat 6955671943920, Int.ofNat 42005989464919, Int.negSucc 12894333981831,
    Int.negSucc 36223338887817, Int.ofNat 7574554881336, Int.ofNat 24112492769322, Int.negSucc 1261628747514, Int.negSucc 12585496163706, Int.negSucc 1645886462101, Int.ofNat 5037827394964, Int.ofNat 1863220860990,
    Int.negSucc 1359946960829, Int.negSucc 1118605782360, Int.ofNat 94975300224, Int.ofNat 425464132025, Int.ofNat 108686431404, Int.negSucc 84973985278, Int.negSucc 54206139626, Int.negSucc 3088307373,
    Int.ofNat 11913434512, Int.ofNat 6398297089, Int.ofNat 224122186, Int.negSucc 864543596, Int.negSucc 519061665, Int.negSucc 69406712, Int.ofNat 40994439, Int.ofNat 32812798,
    Int.ofNat 13534879, Int.ofNat 2772941, Int.ofNat 443542, Int.negSucc 99517, Int.negSucc 44825, Int.negSucc 18581, Int.negSucc 3767, Int.negSucc 818,
    Int.negSucc 114, Int.negSucc 17, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 39671013121979352038, Int.negSucc 79200003871676825537, Int.ofNat 77297495053555465247, Int.negSucc 69986129538105236951, Int.ofNat 54131163960718429622, Int.negSucc 30836143024945543425, Int.ofNat 6680680291623204646, Int.ofNat 10045596416169489525,
    Int.negSucc 15324713272181716132, Int.ofNat 11822245579833015466, Int.negSucc 5668758791237281991, Int.ofNat 1422425685914791615, Int.ofNat 38315965015978115, Int.negSucc 47510486244968733, Int.negSucc 117258231031869369, Int.ofNat 89839035337496938,
    Int.negSucc 5096417267359670, Int.negSucc 22855876997037797, Int.ofNat 9587901733410637, Int.ofNat 2800545407273922, Int.negSucc 3633290327646872, Int.ofNat 480800048125761, Int.ofNat 961553108292657, Int.negSucc 499099889248122,
    Int.negSucc 194112891647446, Int.ofNat 247163543390692, Int.ofNat 26243850347294, Int.negSucc 136997965077132, Int.ofNat 40206934460126, Int.ofNat 65894577796259, Int.negSucc 61338714856944, Int.ofNat 4916685414386,
    Int.ofNat 38991429120240, Int.negSucc 33144154599340, Int.negSucc 6827754981412, Int.ofNat 15272750583276, Int.negSucc 16152457813152, Int.ofNat 9626496507455, Int.ofNat 27153963427809, Int.negSucc 16930857869441,
    Int.negSucc 27103580620167, Int.ofNat 10756852514529, Int.ofNat 20008137405986, Int.negSucc 2980101000844, Int.negSucc 11504851968730, Int.negSucc 999517291628, Int.ofNat 5196458968320, Int.ofNat 1693267116596,
    Int.negSucc 1736485856425, Int.negSucc 1067922082402, Int.ofNat 312193149091, Int.ofNat 400941049514, Int.ofNat 50994075041, Int.negSucc 82564778502, Int.negSucc 51708027392, Int.ofNat 1954682889,
    Int.ofNat 13198454923, Int.ofNat 4873561404, Int.ofNat 44450386, Int.negSucc 1036991505, Int.negSucc 412477132, Int.negSucc 40639482, Int.ofNat 44129030, Int.ofNat 33858252,
    Int.ofNat 9771517, Int.ofNat 2718823, Int.ofNat 37292, Int.negSucc 54540, Int.negSucc 55789, Int.negSucc 12550, Int.negSucc 3439, Int.negSucc 518,
    Int.negSucc 90, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 22848087352929193317, Int.ofNat 43265597795562990231, Int.negSucc 35848362826620859629, Int.ofNat 23570872452093418671, Int.negSucc 8021651127276075450, Int.negSucc 7003689165763823872, Int.ofNat 16743483581991901273, Int.negSucc 18485911132339061219,
    Int.ofNat 13682673794219226851, Int.negSucc 6784750366768543494, Int.ofNat 1793980622591103236, Int.ofNat 125565138178006704, Int.negSucc 163641415597153222, Int.negSucc 145963367594227279, Int.ofNat 175690424901610213, Int.negSucc 44146468948108543,
    Int.negSucc 32963834709126715, Int.ofNat 26574170737884750, Int.negSucc 1458464654745573, Int.negSucc 6762220914911341, Int.ofNat 3043508696002375, Int.ofNat 840733512988224, Int.negSucc 1368948115717938, Int.ofNat 270467550705124,
    Int.ofNat 409861117794185, Int.negSucc 270320369179257, Int.negSucc 59832585406963, Int.ofNat 112379653914617, Int.ofNat 4812446232393, Int.negSucc 41696952337464, Int.negSucc 1129964222360, Int.ofNat 45168449876734,
    Int.negSucc 20768777251450, Int.negSucc 42899610848040, Int.ofNat 37857187619955, Int.ofNat 12974599908735, Int.negSucc 41394400453030, Int.ofNat 16307054988337, Int.ofNat 38260550204690, Int.negSucc 24796923404299,
    Int.negSucc 31381105022986, Int.ofNat 17728446047228, Int.ofNat 21854348549244, Int.negSucc 7902073434614, Int.negSucc 12472449315698, Int.ofNat 1805485547954, Int.ofNat 5655519930329, Int.ofNat 448254218876,
    Int.negSucc 1883178827199, Int.negSucc 702884574514, Int.ofNat 345997627659, Int.ofNat 372100113002, Int.ofNat 31382535323, Int.negSucc 104018053308, Int.negSucc 40285585290, Int.ofNat 8139078660,
    Int.ofNat 11933068306, Int.ofNat 4459537741, Int.negSucc 711561285, Int.negSucc 940951946, Int.negSucc 352182620, Int.negSucc 14776300, Int.ofNat 58109720, Int.ofNat 24918495,
    Int.ofNat 10267696, Int.ofNat 1086062, Int.ofNat 170215, Int.negSucc 135248, Int.negSucc 33821, Int.negSucc 12808, Int.negSucc 2064, Int.negSucc 426,
    Int.negSucc 48, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 705265965993176321, Int.ofNat 2947587312892118334, Int.negSucc 7182386918019634625, Int.ofNat 12912884678269721145, Int.negSucc 18096673121240136240, Int.ofNat 20383330191130477534, Int.negSucc 18378078497636583342, Int.ofNat 12818802230910566776,
    Int.negSucc 6341975718492066637, Int.ofNat 1665896509348190979, Int.ofNat 224591245403964035, Int.negSucc 233609516806155627, Int.negSucc 185097715267033105, Int.ofNat 275653162970631322, Int.negSucc 103799596578085828, Int.negSucc 37680089449596635,
    Int.ofNat 52137364245019297, Int.negSucc 13100970673280995, Int.negSucc 9225013738951821, Int.ofNat 7768464752823886, Int.negSucc 733695300402174, Int.negSucc 2074854056365014, Int.ofNat 1183919872373161, Int.ofNat 251676395819538,
    Int.negSucc 598140723329896, Int.ofNat 131244742988524, Int.ofNat 225310285153124, Int.negSucc 160356632253371, Int.negSucc 22811692177546, Int.ofNat 88299161628708, Int.negSucc 37462717656862, Int.negSucc 13633480782640,
    Int.ofNat 18988328484215, Int.negSucc 8724752675383, Int.ofNat 3189026907791, Int.negSucc 11262912839618, Int.negSucc 10682453781004, Int.ofNat 33319865548515, Int.ofNat 13409860652928, Int.negSucc 35800539213338,
    Int.negSucc 14713795809034, Int.ofNat 24078174360924, Int.ofNat 12936963949319, Int.negSucc 10983811930304, Int.negSucc 8830902942148, Int.ofNat 2949514013931, Int.ofNat 4722521446996, Int.ofNat 163781738906,
    Int.negSucc 1937254830040, Int.negSucc 648737717849, Int.ofNat 532685554017, Int.ofNat 345474507594, Int.negSucc 46804845291, Int.negSucc 93897430213, Int.negSucc 30260356862, Int.ofNat 10611970457,
    Int.ofNat 12873036809, Int.ofNat 2525953001, Int.negSucc 859345621, Int.negSucc 955536627, Int.negSucc 276710372, Int.ofNat 38600024, Int.ofNat 43668985, Int.ofNat 29036327,
    Int.ofNat 5050073, Int.ofNat 1498838, Int.negSucc 229097, Int.negSucc 63422, Int.negSucc 42046, Int.negSucc 7191, Int.negSucc 1820, Int.negSucc 220,
    Int.negSucc 35, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9667391341840955375, Int.negSucc 19513946308267594423, Int.ofNat 19797039291606785094, Int.negSucc 19505151479129193346, Int.ofNat 17824758853085963852, Int.negSucc 14321292808508959775, Int.ofNat 9449853500949011725, Int.negSucc 4561124767111548375,
    Int.ofNat 1134383519452846102, Int.ofNat 238328150616198274, Int.negSucc 159492690983463538, Int.negSucc 267023829259798217, Int.ofNat 365388565133469458, Int.negSucc 159160556136270546, Int.negSucc 40885848211292389, Int.ofNat 82929668731026973,
    Int.negSucc 31982917315897725, Int.negSucc 9816041781061648, Int.ofNat 14599211941955426, Int.negSucc 4234688606812500, Int.negSucc 2340748124200858, Int.ofNat 2601114796899057, Int.negSucc 555588890449955, Int.negSucc 714023692920258,
    Int.ofNat 550877653104485, Int.ofNat 71765182142347, Int.negSucc 261011185407328, Int.ofNat 47010230601455, Int.ofNat 124873218238503, Int.negSucc 72008225819727, Int.negSucc 39719397722723, Int.ofNat 79869043055411,
    Int.negSucc 23694045654047, Int.negSucc 57075313834859, Int.ofNat 41734816755461, Int.ofNat 14375347305275, Int.negSucc 31170364585900, Int.ofNat 19802938085836, Int.ofNat 20442003961782, Int.negSucc 30651826024316,
    Int.negSucc 16239067635246, Int.ofNat 24185860767914, Int.ofNat 13415557462307, Int.negSucc 13157794679156, Int.negSucc 9360763292872, Int.ofNat 5096294595371, Int.ofNat 5137199424217, Int.negSucc 1166209427734,
    Int.negSucc 2101378241533, Int.negSucc 107745006365, Int.ofNat 557613400592, Int.ofNat 235695662320, Int.negSucc 54617135699, Int.negSucc 101109537906, Int.negSucc 19816089232, Int.ofNat 17437583936,
    Int.ofNat 9934413605, Int.ofNat 1919597803, Int.negSucc 1366080497, Int.negSucc 849084265, Int.negSucc 150195702, Int.ofNat 29544575, Int.ofNat 62480875, Int.ofNat 15549862,
    Int.ofNat 6474426, Int.negSucc 66680, Int.negSucc 13984, Int.negSucc 120272, Int.negSucc 21436, Int.negSucc 7030, Int.negSucc 896, Int.negSucc 166,
    Int.negSucc 15, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7180229656834847632, Int.ofNat 14017917459413249601, Int.negSucc 12944135819959658293, Int.ofNat 11061406031833769068, Int.negSucc 8419428639934525465, Int.ofNat 5363369165526643701, Int.negSucc 2544964260599153692, Int.ofNat 645432727396627352,
    Int.ofNat 64293395628932672, Int.ofNat 70071203439924921, Int.negSucc 378399041014611236, Int.ofNat 406849152705299982, Int.negSucc 172890250299845018, Int.negSucc 54887047455973969, Int.ofNat 113765276468573074, Int.negSucc 53082379803986692,
    Int.negSucc 8837493704084421, Int.ofNat 22815353640511273, Int.negSucc 9657582250859058, Int.negSucc 1880451580250493, Int.ofNat 4172174327619122, Int.negSucc 1816986684727509, Int.negSucc 530870982249621, Int.ofNat 1086752818104796,
    Int.negSucc 363701473327540, Int.negSucc 303642600966015, Int.ofNat 301957034290005, Int.negSucc 1088043233205, Int.negSucc 109325392564176, Int.ofNat 39775460549277, Int.ofNat 32962651552277, Int.negSucc 23403750145072,
    Int.negSucc 32186070566341, Int.ofNat 26438289570808, Int.ofNat 25884250512855, Int.negSucc 43706007788320, Int.negSucc 6562421202895, Int.ofNat 54469494220183, Int.negSucc 4222013658125, Int.negSucc 49383854423603,
    Int.ofNat 2936093404267, Int.ofNat 33767533392720, Int.ofNat 1468912566632, Int.negSucc 17676249726042, Int.negSucc 3382670328355, Int.ofNat 6858877393484, Int.ofNat 2865409886790, Int.negSucc 1640888070335,
    Int.negSucc 1601662855076, Int.negSucc 34361057667, Int.ofNat 609206800030, Int.ofNat 212194625632, Int.negSucc 129501077750, Int.negSucc 85148238287, Int.negSucc 2837138278, Int.ofNat 16187837428,
    Int.ofNat 9825370183, Int.ofNat 79397367, Int.negSucc 1425649913, Int.negSucc 680745750, Int.negSucc 122638265, Int.ofNat 92124871, Int.ofNat 34820924, Int.ofNat 20718088,
    Int.ofNat 1368499, Int.ofNat 541720, Int.negSucc 292159, Int.negSucc 51926, Int.negSucc 24513, Int.negSucc 3270, Int.negSucc 718, Int.negSucc 67,
    Int.negSucc 9, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2967574956029552008, Int.negSucc 5670924855674590327, Int.ofNat 4911579760751650955, Int.negSucc 3770067600485632624, Int.ofNat 2459996683911056615, Int.negSucc 1277623295467379657, Int.ofNat 501862317503464827, Int.negSucc 236407064921125060,
    Int.ofNat 320479500283269181, Int.negSucc 435883479898760196, Int.ofNat 359099546543040677, Int.negSucc 121044599926436553, Int.negSucc 86636466325304540, Int.ofNat 136314948749217280, Int.negSucc 66432305495944535, Int.negSucc 9568477085773878,
    Int.ofNat 31639781420080787, Int.negSucc 16266355378292754, Int.negSucc 765241111355342, Int.ofNat 5797229377365847, Int.negSucc 3442500453314708, Int.ofNat 142967293504291, Int.ofNat 1349466948338273, Int.negSucc 918165110683430,
    Int.negSucc 134472356952150, Int.ofNat 522190201417515, Int.negSucc 185217190647689, Int.negSucc 168303748635540, Int.ofNat 185061419779482, Int.negSucc 17225426738335, Int.negSucc 83940066668342, Int.ofNat 65903724130578,
    Int.ofNat 2211623091178, Int.negSucc 45792841486707, Int.ofNat 13273037547858, Int.ofNat 10926716574677, Int.ofNat 4547395244468, Int.ofNat 14883086702041, Int.negSucc 14793208206761, Int.negSucc 24844877190815,
    Int.ofNat 10294392755029, Int.ofNat 21951632086026, Int.negSucc 2044800049777, Int.negSucc 13871442670320, Int.negSucc 2438842231820, Int.ofNat 6674724835820, Int.ofNat 2909870533388, Int.negSucc 2386292229331,
    Int.negSucc 1725835074573, Int.ofNat 506471868858, Int.ofNat 625684693013, Int.ofNat 34143266083, Int.negSucc 123222005113, Int.negSucc 69177472025, Int.ofNat 3181495892, Int.ofNat 21035001505,
    Int.ofNat 5906794366, Int.negSucc 578052115, Int.negSucc 1508353902, Int.negSucc 587995551, Int.ofNat 37150622, Int.ofNat 50509417, Int.ofNat 52721892, Int.ofNat 6655325,
    Int.ofNat 3058324, Int.negSucc 565282, Int.negSucc 85779, Int.negSucc 77066, Int.negSucc 10632, Int.negSucc 2848, Int.negSucc 279, Int.negSucc 42,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 959133625191075736, Int.ofNat 1817225661728893233, Int.negSucc 1541315440664224574, Int.ofNat 1167235489087767960, Int.negSucc 802110925862545704, Int.ofNat 544011063667180474, Int.negSucc 429805377048002997, Int.ofNat 405050684696789991,
    Int.negSucc 358863149219609935, Int.ofNat 218392995529777342, Int.negSucc 20599419464179913, Int.negSucc 122760504305151104, Int.ofNat 139098016842222320, Int.negSucc 62444957444429705, Int.negSucc 15445078796847642, Int.ofNat 39405636790713485,
    Int.negSucc 21816153255925905, Int.ofNat 94114265222521, Int.ofNat 7629321284992701, Int.negSucc 5291412258515805, Int.ofNat 1071309031150596, Int.ofNat 1376540214208676, Int.negSucc 1575568276893675, Int.ofNat 410326606637908,
    Int.ofNat 526672897256779, Int.negSucc 464998436802084, Int.negSucc 32558289623560, Int.ofNat 237144085417026, Int.negSucc 71065848610588, Int.negSucc 95268227060386, Int.ofNat 93476211654612, Int.ofNat 7029010101353,
    Int.negSucc 91758739551214, Int.ofNat 41300213277220, Int.ofNat 54612553326671, Int.negSucc 55121511204575, Int.negSucc 7906526144027, Int.ofNat 52307611516649, Int.negSucc 17464686808483, Int.negSucc 43339231483371,
    Int.ofNat 18896740337703, Int.ofNat 31058004461834, Int.negSucc 10562908939624, Int.negSucc 18453988420238, Int.ofNat 3391182202103, Int.ofNat 8729506132143, Int.negSucc 79270821143, Int.negSucc 3040814992608,
    Int.negSucc 671585488186, Int.ofNat 612712523742, Int.ofNat 458610290769, Int.ofNat 19666727647, Int.negSucc 159317851388, Int.negSucc 52627100606, Int.ofNat 21743424958, Int.ofNat 16096412199,
    Int.ofNat 4611970045, Int.negSucc 1742943331, Int.negSucc 1443219076, Int.negSucc 283890267, Int.ofNat 4215775, Int.ofNat 105964608, Int.ofNat 20149379, Int.ofNat 11416076,
    Int.negSucc 690797, Int.ofNat 8175, Int.negSucc 217342, Int.negSucc 30371, Int.negSucc 10358, Int.negSucc 1062, Int.negSucc 185, Int.negSucc 12,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 387811168076555410, Int.negSucc 745416069500293406, Int.ofNat 664410159055440129, Int.negSucc 556999645106586344, Int.ofNat 450225259466049052, Int.negSucc 358036790061118419, Int.ofNat 272110922881491137, Int.negSucc 170725162022466899,
    Int.ofNat 46171492459129392, Int.ofNat 72936981062932915, Int.negSucc 135255130779255424, Int.ofNat 114073312867100708, Int.negSucc 39397826587785027, Int.negSucc 26129867373360778, Int.ofNat 43715547762862322, Int.negSucc 23856497776268923,
    Int.negSucc 135107666240278, Int.ofNat 9387960452644705, Int.negSucc 6904468122554402, Int.ofNat 1853844397370874, Int.ofNat 1317456466823391, Int.negSucc 2100772020061396, Int.ofNat 1064430653183570, Int.ofNat 381941440680491,
    Int.negSucc 828204295775120, Int.ofNat 299250764128486, Int.ofNat 236138864220340, Int.negSucc 251072877590928, Int.ofNat 26995489576788, Int.ofNat 88013213989311, Int.negSucc 53872468241220, Int.negSucc 24006044258411,
    Int.ofNat 33543163881962, Int.ofNat 14670661291215, Int.negSucc 39143304586861, Int.negSucc 9478883479789, Int.ofNat 55066466163249, Int.ofNat 6116363581324, Int.negSucc 55414035546073, Int.negSucc 7609457904322,
    Int.ofNat 39301505714648, Int.ofNat 9252285531552, Int.negSucc 19962784685084, Int.negSucc 8020613048193, Int.ofNat 6742670929038, Int.ofNat 5115340932177, Int.negSucc 800195711786, Int.negSucc 2470220787402,
    Int.negSucc 654612992753, Int.ofNat 852314398507, Int.ofNat 463701110803, Int.negSucc 158086431033, Int.negSucc 141479670850, Int.negSucc 16033969430, Int.ofNat 20681272669, Int.ofNat 16786892217,
    Int.ofNat 1005919762, Int.negSucc 2146587792, Int.negSucc 1090516043, Int.negSucc 251791434, Int.ofNat 152600625, Int.ofNat 44167452, Int.ofNat 33798603, Int.ofNat 416556,
    Int.ofNat 798961, Int.negSucc 544015, Int.negSucc 73777, Int.negSucc 34611, Int.negSucc 3702, Int.negSucc 746, Int.negSucc 51, Int.negSucc 5,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 145637037565870099, Int.ofNat 278435200945171113, Int.negSucc 242537440109380631, Int.ofNat 190074171776673644, Int.negSucc 128032856446355657, Int.ofNat 61291350554141903, Int.ofNat 6421412752572202, Int.negSucc 67456807856531996,
    Int.ofNat 106575956618732322, Int.negSucc 106934174151529280, Int.ofNat 66072122156301610, Int.negSucc 6484028049176728, Int.negSucc 36393656898442666, Int.ofNat 42255552909996467, Int.negSucc 20981817595471200, Int.negSucc 1950088166914129,
    Int.ofNat 10883390488811298, Int.negSucc 8080347694213737, Int.ofNat 2464251392192222, Int.ofNat 1176212009144064, Int.negSucc 2382505112897796, Int.ofNat 1650864235179281, Int.ofNat 13065214925635, Int.negSucc 1009058974908246,
    Int.ofNat 651225998182083, Int.ofNat 168524884630867, Int.negSucc 435664598267071, Int.ofNat 168263466418386, Int.ofNat 126667623812830, Int.negSucc 168478124311942, Int.ofNat 47669744229260, Int.ofNat 61221889110102,
    Int.negSucc 87549629129317, Int.ofNat 5489078266582, Int.ofNat 55251060053973, Int.negSucc 13964511431192, Int.negSucc 9283182670139, Int.ofNat 6696421708693, Int.negSucc 18222669133811, Int.negSucc 6235569193483,
    Int.ofNat 23094900919153, Int.ofNat 9124960121721, Int.negSucc 16140333261571, Int.negSucc 9203654753429, Int.ofNat 7934217709418, Int.ofNat 6359666142020, Int.negSucc 2754835988564, Int.negSucc 3080663011452,
    Int.ofNat 499535833939, Int.ofNat 977769599518, Int.ofNat 111004768029, Int.negSucc 159457835594, Int.negSucc 114083680810, Int.negSucc 5929208697, Int.ofNat 32393348686, Int.ofNat 9902314792,
    Int.negSucc 694657807, Int.negSucc 2286899871, Int.negSucc 953500366, Int.ofNat 81550890, Int.ofNat 63586928, Int.ofNat 82854704, Int.ofNat 5726785, Int.ofNat 4119029,
    Int.negSucc 1182065, Int.negSucc 139371, Int.negSucc 106310, Int.negSucc 11796, Int.negSucc 2788, Int.negSucc 201, Int.negSucc 23, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1314839088538142, Int.ofNat 2451165220840564, Int.negSucc 16493921063078069, Int.ofNat 36264676235702431, Int.negSucc 57264799031029108, Int.ofNat 74375282414386705, Int.negSucc 82081272054476961, Int.ofNat 75166663853063086,
    Int.negSucc 51225169257832101, Int.ofNat 14878776422070083, Int.ofNat 20588088290749334, Int.negSucc 39159932490086489, Int.ofNat 33949243291062894, Int.negSucc 13590860596002593, Int.negSucc 5147784540515042, Int.ofNat 11886821453395087,
    Int.negSucc 8564513789583014, Int.ofNat 2675074730677716, Int.ofNat 1238731427542353, Int.negSucc 2714450830865491, Int.ofNat 2232495301229277, Int.negSucc 502482769783218, Int.negSucc 1007744469110611, Int.ofNat 1066430059802111,
    Int.negSucc 121251174891091, Int.negSucc 478227890750580, Int.ofNat 321569782340162, Int.ofNat 76505125770116, Int.negSucc 205561456398141, Int.ofNat 70361690558991, Int.ofNat 73744378113497, Int.negSucc 114415511609310,
    Int.ofNat 16114053086973, Int.ofNat 95333777461454, Int.negSucc 60734981494309, Int.negSucc 43449306332669, Int.ofNat 73271608868100, Int.ofNat 2589221443714, Int.negSucc 66199820550321, Int.ofNat 10785581853588,
    Int.ofNat 48338737113493, Int.negSucc 7721952353921, Int.negSucc 28409373373825, Int.ofNat 2122628905687, Int.ofNat 13044614644988, Int.ofNat 695270562832, Int.negSucc 4292225121674, Int.negSucc 1137555032589,
    Int.ofNat 734470159832, Int.ofNat 686872677159, Int.ofNat 98784508040, Int.negSucc 236399197279, Int.negSucc 92592645116, Int.ofNat 32909660995, Int.ofNat 24425429452, Int.ofNat 6786182160,
    Int.negSucc 2676882101, Int.negSucc 2236064641, Int.negSucc 355164768, Int.ofNat 9111836, Int.ofNat 167610338, Int.ofNat 20990259, Int.ofNat 14777557, Int.negSucc 2117410,
    Int.negSucc 132581, Int.negSucc 299968, Int.negSucc 34242, Int.negSucc 9686, Int.negSucc 733, Int.negSucc 93, Int.negSucc 3, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26466026576373470, Int.negSucc 52994258981142515, Int.ofNat 52706761302345552, Int.negSucc 50714597159838516, Int.ofNat 45351296509345841, Int.negSucc 35169657973895909, Int.ofNat 19791226482551777, Int.negSucc 671683018517085,
    Int.negSucc 18165846902909132, Int.ofNat 30722979603128648, Int.negSucc 31724410083036553, Int.ofNat 20786442774378579, Int.negSucc 4270254999426826, Int.negSucc 8456846171395358, Int.ofNat 11937636258476621, Int.negSucc 8031709155496241,
    Int.ofNat 2243587851627547, Int.ofNat 1665210591251884, Int.negSucc 3139838736548761, Int.ofNat 2656791948886285, Int.negSucc 816452508447348, Int.negSucc 1053874081350467, Int.ofNat 1505720900888946, Int.negSucc 517289110452734,
    Int.negSucc 493525427196750, Int.ofNat 586937485278229, Int.negSucc 115874569367910, Int.negSucc 197024832600043, Int.ofNat 162632044048593, Int.negSucc 11418160109759, Int.negSucc 74465989673624, Int.ofNat 46518900033864,
    Int.ofNat 26551716629679, Int.negSucc 50183753967649, Int.negSucc 9867146193070, Int.ofNat 63250978087402, Int.ofNat 5992423458048, Int.negSucc 65262623785285, Int.negSucc 8783752725541, Int.ofNat 48121024803988,
    Int.ofNat 11410802497823, Int.negSucc 24778310435504, Int.negSucc 10222573003065, Int.ofNat 7927954173929, Int.ofNat 6675304125580, Int.negSucc 340814927175, Int.negSucc 3303435986688, Int.negSucc 1273389202251,
    Int.ofNat 1185432853453, Int.ofNat 769853679263, Int.negSucc 238834720731, Int.negSucc 223058424082, Int.negSucc 17329815437, Int.ofNat 31296517267, Int.ofNat 24148419274, Int.ofNat 914806241,
    Int.negSucc 3555608155, Int.negSucc 1496174806, Int.negSucc 299997067, Int.ofNat 264819209, Int.ofNat 52686400, Int.ofNat 43251813, Int.negSucc 2652435, Int.ofNat 401660,
    Int.negSucc 775570, Int.negSucc 89871, Int.negSucc 31352, Int.negSucc 2497, Int.negSucc 349, Int.negSucc 12, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2594852000847327, Int.ofNat 4273601056502379, Int.negSucc 1526660635438392, Int.negSucc 3017961932839369, Int.ofNat 9045820202390591, Int.negSucc 15779997444474441, Int.ofNat 21784411476389290, Int.negSucc 25130992437274046,
    Int.ofNat 23891530027063558, Int.negSucc 17261253474439403, Int.ofNat 6645741721921186, Int.ofNat 4135300020678663, Int.negSucc 10690121667623991, Int.ofNat 10929873256254158, Int.negSucc 6522714454624083, Int.ofNat 1170751417234730,
    Int.ofNat 2408957638148686, Int.negSucc 3600681382575843, Int.ofNat 2854471145530753, Int.negSucc 860203906675819, Int.negSucc 1164050481537992, Int.ofNat 1790798027267853, Int.negSucc 800253904123682, Int.negSucc 508580698565665,
    Int.ofNat 849556365288721, Int.negSucc 293401554217617, Int.negSucc 238558134124904, Int.ofNat 316197173298876, Int.negSucc 112679624804743, Int.negSucc 86483152531002, Int.ofNat 129797737550094, Int.negSucc 66143535416455,
    Int.negSucc 46997141604125, Int.ofNat 89345675018813, Int.ofNat 1717995829231, Int.negSucc 46513269303166, Int.ofNat 8339973149489, Int.ofNat 2479677105665, Int.negSucc 12296339622976, Int.ofNat 16712233618993,
    Int.ofNat 15707465876886, Int.negSucc 16193935169919, Int.negSucc 14768010451331, Int.ofNat 9239283673509, Int.ofNat 9993517459493, Int.negSucc 3588716774164, Int.negSucc 4826440789282, Int.ofNat 783494489878,
    Int.ofNat 1546075821485, Int.ofNat 92910892024, Int.negSucc 262453281846, Int.negSucc 149726324435, Int.negSucc 3474406303, Int.ofNat 48870198462, Int.ofNat 13193815148, Int.negSucc 2677579198,
    Int.negSucc 3415892763, Int.negSucc 1192028015, Int.ofNat 256640215, Int.ofNat 96027351, Int.ofNat 108020621, Int.negSucc 143472, Int.ofNat 2998174, Int.negSucc 1827581,
    Int.negSucc 209921, Int.negSucc 94759, Int.negSucc 7954, Int.negSucc 1228, Int.negSucc 43, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8965936133945312, Int.ofNat 18051962567352180, Int.negSucc 18304954121646490, Int.ofNat 18442618115507901, Int.negSucc 18007782823416255, Int.ofNat 16471453139301140, Int.negSucc 13309014656976621, Int.ofNat 8343425932657656,
    Int.negSucc 1986490511660950, Int.negSucc 4494289572615575, Int.ofNat 9264932533789410, Int.negSucc 10679547888702359, Int.ofNat 8394679702856265, Int.negSucc 3803918937862871, Int.negSucc 779511851216041, Int.ofNat 3555843722327103,
    Int.negSucc 4083354410763891, Int.ofNat 2791208179084847, Int.negSucc 566773375019400, Int.negSucc 1437876136493818, Int.ofNat 2024045877747700, Int.negSucc 992923950127549, Int.negSucc 457607108022741, Int.ofNat 999442593659301,
    Int.negSucc 447881269273798, Int.negSucc 239996413125415, Int.ofNat 393878406944751, Int.negSucc 153140297268785, Int.negSucc 112941456744888, Int.ofNat 173849441685463, Int.negSucc 81519381043864, Int.negSucc 62861906764769,
    Int.ofNat 137307462793071, Int.negSucc 33059943788917, Int.negSucc 96179319215749, Int.ofNat 78444477556344, Int.ofNat 35246476978802, Int.negSucc 84053991326329, Int.negSucc 1113829405865, Int.ofNat 66593909180063,
    Int.negSucc 6038365737520, Int.negSucc 41413297422152, Int.ofNat 2869644043055, Int.ofNat 19977668579199, Int.ofNat 221268283324, Int.negSucc 6964304151181, Int.negSucc 1138131197481, Int.ofNat 1371997189082,
    Int.ofNat 837912948306, Int.ofNat 65531229596, Int.negSucc 336952918961, Int.negSucc 124914734540, Int.ofNat 61800328925, Int.ofNat 36027317070, Int.ofNat 5206438591, Int.negSucc 5030093488,
    Int.negSucc 3034473994, Int.negSucc 159085255, Int.ofNat 101078206, Int.ofNat 232603540, Int.ofNat 12146110, Int.ofNat 11900784, Int.negSucc 3883844, Int.negSucc 421286,
    Int.negSucc 267890, Int.negSucc 23739, Int.negSucc 4051, Int.negSucc 146, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2832585570278468, Int.negSucc 5382597315752376, Int.ofNat 4512417419519968, Int.negSucc 3036875714913829, Int.ofNat 943823485748908, Int.ofNat 1660118215857951, Int.negSucc 4529597952307167, Int.ofNat 7158296277230619,
    Int.negSucc 8900913966953732, Int.ofNat 9051718945994029, Int.negSucc 7297717549571373, Int.ofNat 3917020985406188, Int.ofNat 8337662959843, Int.negSucc 3157782988246985, Int.ofNat 4515252482412173, Int.negSucc 3948985897079952,
    Int.ofNat 2018449578806965, Int.ofNat 322117466452257, Int.negSucc 1994748821589174, Int.ofNat 2215838528523760, Int.negSucc 996649625483654, Int.negSucc 540829757101628, Int.ofNat 1169613567173180, Int.negSucc 653122682185856,
    Int.negSucc 161890059578015, Int.ofNat 447313839703996, Int.negSucc 229341480758365, Int.negSucc 52070522183825, Int.ofNat 146567021211088, Int.negSucc 89048838803313, Int.negSucc 23855435770623, Int.ofNat 90175589462256,
    Int.negSucc 44942319525678, Int.negSucc 55387880401138, Int.ofNat 84258913777737, Int.ofNat 24498519381177, Int.negSucc 94361311861569, Int.negSucc 10945622465170, Int.ofNat 74367220870343, Int.ofNat 9104285273712,
    Int.negSucc 41877759693722, Int.negSucc 8901822209208, Int.ofNat 15802448932427, Int.ofNat 6775726561067, Int.negSucc 2562796893118, Int.negSucc 3887138556923, Int.negSucc 1198905502345, Int.ofNat 1639188669011,
    Int.ofNat 1021442821049, Int.negSucc 431523842864, Int.negSucc 340333450090, Int.ofNat 20623517176, Int.ofNat 58050431458, Int.ofNat 26622995268, Int.negSucc 2728478388, Int.negSucc 5766943598,
    Int.negSucc 1519390253, Int.negSucc 94726777, Int.ofNat 426085725, Int.ofNat 47221352, Int.ofNat 37182473, Int.negSucc 7285647, Int.negSucc 658862, Int.negSucc 709441,
    Int.negSucc 66512, Int.negSucc 12555, Int.negSucc 465, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3080581354878118, Int.negSucc 6266811719360673, Int.ofNat 6538321714595651, Int.negSucc 6916546273127527, Int.ofNat 7246104114129358, Int.negSucc 7351328470330668, Int.ofNat 6987919984836785, Int.negSucc 5958689271926662,
    Int.ofNat 4155254891868063, Int.negSucc 1707042158737734, Int.negSucc 971930136243630, Int.ofNat 3232750534711490, Int.negSucc 4404438992497007, Int.ofNat 4143368827096538, Int.negSucc 2603365481063637, Int.ofNat 442026505049998,
    Int.ofNat 1491070304602561, Int.negSucc 2424057875485687, Int.ofNat 2003218709660041, Int.negSucc 578515068231874, Int.negSucc 868571320409565, Int.ofNat 1347798773084712, Int.negSucc 733629415737797, Int.negSucc 179061798385665,
    Int.ofNat 585284316750116, Int.negSucc 369359373558109, Int.ofNat 9711061028700, Int.ofNat 159923630491866, Int.negSucc 168999049302263, Int.ofNat 62922886697124, Int.ofNat 51731621646968, Int.negSucc 93647530018563,
    Int.ofNat 49255123610216, Int.ofNat 60215815443221, Int.negSucc 59088601226063, Int.negSucc 34845861579800, Int.ofNat 25025966430987, Int.ofNat 14602392707766, Int.ofNat 3646449261923, Int.ofNat 3121722150815,
    Int.negSucc 12810255270700, Int.negSucc 12002849553279, Int.ofNat 10118302319854, Int.ofNat 11386151989730, Int.negSucc 5042539007731, Int.negSucc 6572959871273, Int.ofNat 1621975972141, Int.ofNat 2443726294074,
    Int.negSucc 174031279650, Int.negSucc 528772231058, Int.negSucc 127263350752, Int.ofNat 40772565678, Int.ofNat 64829895554, Int.ofNat 10542581903, Int.negSucc 7873430929, Int.negSucc 4431805898,
    Int.negSucc 861670226, Int.ofNat 628823884, Int.ofNat 122987574, Int.ofNat 99656713, Int.negSucc 11477677, Int.negSucc 480807, Int.negSucc 1762108, Int.negSucc 175250,
    Int.negSucc 36621, Int.negSucc 1391, Int.negSucc 17, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 1933625178863016, Int.ofNat 3780164945330096, Int.negSucc 3497596253119672, Int.ofNat 3004390333593829, Int.negSucc 2259538498463702, Int.ofNat 1255245965049891, Int.negSucc 12352585700213, Int.negSucc 1365531166588944,
    Int.ofNat 2682516474587989, Int.negSucc 3667230235622825, Int.ofNat 4011781867505338, Int.negSucc 3536464082273612, Int.ofNat 2247785989190156, Int.negSucc 499611100675640, Int.negSucc 1192856517355175, Int.ofNat 2220404512215776,
    Int.negSucc 2249278542726992, Int.ofNat 1302936186496946, Int.ofNat 105324075819888, Int.negSucc 1167884518867376, Int.ofNat 1313042482346856, Int.negSucc 561069968032177, Int.negSucc 327218904296213, Int.ofNat 685918814986712,
    Int.negSucc 422471264120753, Int.negSucc 32532719147362, Int.ofNat 240045884294422, Int.negSucc 231614602040204, Int.ofNat 91747381622640, Int.ofNat 81142009501083, Int.negSucc 156905672048107, Int.ofNat 104759260724495,
    Int.ofNat 62981501655662, Int.negSucc 145240109230216, Int.ofNat 29407435402055, Int.ofNat 88295283812859, Int.negSucc 71851047865745, Int.negSucc 27704958517843, Int.ofNat 73436204548599, Int.negSucc 144181559304,
    Int.negSucc 53633819611534, Int.ofNat 4652846100513, Int.ofNat 29757708779629, Int.negSucc 2063695319196, Int.negSucc 12183963514378, Int.negSucc 87592198538, Int.ofNat 3268233843531, Int.ofNat 642420005473,
    Int.negSucc 358798937504, Int.negSucc 397932043442, Int.negSucc 86739624648, Int.ofNat 109373460564, Int.ofNat 43491430777, Int.negSucc 4896740176, Int.negSucc 8899979671, Int.negSucc 2843901957,
    Int.ofNat 603728622, Int.ofNat 248711149, Int.ofNat 236605644, Int.negSucc 12952741, Int.ofNat 1673802, Int.negSucc 4108881, Int.negSucc 434894, Int.negSucc 100700,
    Int.negSucc 3918, Int.negSucc 50, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1030045615286079, Int.ofNat 2109276741183020, Int.negSucc 2295927350903439, Int.ofNat 2549739897078416, Int.negSucc 2873988289674916, Int.ofNat 3153463175407514, Int.negSucc 3342886369450632, Int.ofNat 3287008809306214,
    Int.negSucc 2928955579134983, Int.ofNat 2171191934487616, Int.negSucc 1086970244359016, Int.negSucc 187863651740875, Int.ofNat 1352356595641043, Int.negSucc 2083452707559359, Int.ofNat 2145519178508109, Int.negSucc 1482894794221667,
    Int.ofNat 384388143964277, Int.ofNat 720554602995305, Int.negSucc 1272886180778140, Int.ofNat 1069080584508885, Int.negSucc 300800014247833, Int.negSucc 443285433284636, Int.ofNat 653375192237227, Int.negSucc 360068812118208,
    Int.negSucc 76960937338213, Int.ofNat 266499868673579, Int.negSucc 203246341840302, Int.ofNat 56538636493586, Int.ofNat 88852694752179, Int.negSucc 154173188534361, Int.ofNat 89644595019125, Int.ofNat 67339649873574,
    Int.negSucc 148199655343265, Int.ofNat 52403995704471, Int.ofNat 105969581019336, Int.negSucc 118098100104050, Int.negSucc 47821643785422, Int.ofNat 116816645858797, Int.ofNat 16062851681314, Int.negSucc 78368223932091,
    Int.negSucc 6374567502754, Int.ofNat 37594103521663, Int.ofNat 4416482912020, Int.negSucc 11915828840635, Int.negSucc 3278142452963, Int.ofNat 1470255181561, Int.ofNat 1863910555350, Int.ofNat 670537956223,
    Int.negSucc 698034703925, Int.negSucc 402560412987, Int.ofNat 123395286372, Int.ofNat 98725128260, Int.ofNat 11661691204, Int.negSucc 12829351403, Int.negSucc 6852218094, Int.negSucc 230275852,
    Int.ofNat 383946306, Int.ofNat 504410470, Int.negSucc 1037086, Int.ofNat 10143831, Int.negSucc 9001155, Int.negSucc 1017817, Int.negSucc 261451, Int.negSucc 10418,
    Int.negSucc 135, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1126703850029633, Int.negSucc 2225618237880598, Int.ofNat 2141265804052486, Int.negSucc 1979981186935805, Int.ofNat 1727175095352067, Int.negSucc 1350760496809969, Int.ofNat 850839177532700, Int.negSucc 219202257131027,
    Int.negSucc 477062721041813, Int.ofNat 1172838197960063, Int.negSucc 1705960395870163, Int.ofNat 1961476707701696, Int.negSucc 1795484338491829, Int.ofNat 1226245011211107, Int.negSucc 357822259549596, Int.negSucc 527148420625318,
    Int.ofNat 1119148170168055, Int.negSucc 1190692304732553, Int.ofNat 727695593812163, Int.negSucc 23282083191911, Int.negSucc 522967913485975, Int.ofNat 614897260995313, Int.negSucc 312206505009349, Int.negSucc 53923894973175,
    Int.ofNat 230040673946858, Int.negSucc 190213005519261, Int.ofNat 66931158578226, Int.ofNat 26722591585982, Int.negSucc 104858126191696, Int.ofNat 101740469991651, Int.ofNat 15265707137895, Int.negSucc 92568097046206,
    Int.ofNat 68614014441798, Int.ofNat 39426153587160, Int.negSucc 108054877756016, Int.negSucc 9238676522409, Int.ofNat 96545946279216, Int.ofNat 5286293403154, Int.negSucc 55846217463336, Int.negSucc 8551247129444,
    Int.ofNat 18064296369856, Int.ofNat 8679611654373, Int.ofNat 1132416423818, Int.negSucc 5848196401663, Int.negSucc 5005438333868, Int.ofNat 2737946469694, Int.ofNat 2939291278440, Int.negSucc 776568905718,
    Int.negSucc 914559153323, Int.ofNat 39418259780, Int.ofNat 156630751517, Int.ofNat 53190325441, Int.negSucc 9660193493, Int.negSucc 13342997097, Int.negSucc 2980613926, Int.ofNat 349578272,
    Int.ofNat 969396836, Int.ofNat 49380761, Int.ofNat 35299235, Int.negSucc 18533048, Int.negSucc 2249287, Int.negSucc 641833, Int.negSucc 26187, Int.negSucc 346,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 270432882549930, Int.negSucc 572838155740090, Int.ofNat 666868650423846, Int.negSucc 817192470867535, Int.ofNat 1008877444833297, Int.negSucc 1223455101880644, Int.ofNat 1420116481466491, Int.negSucc 1562036142142604,
    Int.ofNat 1581309527971458, Int.negSucc 1443608630844409, Int.ofNat 1098362588370517, Int.negSucc 583377377241959, Int.negSucc 49822505417764, Int.ofNat 640904882111573, Int.negSucc 1041531703545965, Int.ofNat 1105395256841069,
    Int.negSucc 798594777536269, Int.ofNat 252782896846740, Int.ofNat 320558942225319, Int.negSucc 624882203815124, Int.ofNat 581913274885526, Int.negSucc 257787758287823, Int.negSucc 91681402647588, Int.ofNat 254235059668070,
    Int.negSucc 256229443978383, Int.ofNat 126787890125350, Int.ofNat 1337289626732, Int.negSucc 113944253820319, Int.ofNat 177186735290883, Int.negSucc 62276852255767, Int.negSucc 80194223774601, Int.ofNat 126994178241307,
    Int.negSucc 53663759784325, Int.negSucc 91959188829225, Int.ofNat 84431873225558, Int.ofNat 31813941763705, Int.negSucc 48715079844313, Int.ofNat 14058893131116, Int.ofNat 12238682394262, Int.negSucc 32599983667629,
    Int.ofNat 3135542667185, Int.ofNat 28733788002231, Int.negSucc 4588919832362, Int.negSucc 16280004205079, Int.ofNat 2113602231511, Int.ofNat 6153982551815, Int.negSucc 287258369652, Int.negSucc 1432614576846,
    Int.negSucc 219830892117, Int.ofNat 152669838847, Int.ofNat 128078885461, Int.ofNat 14291365356, Int.negSucc 21219515686, Int.negSucc 9363946839, Int.negSucc 325707020, Int.ofNat 1672939121,
    Int.ofNat 188405573, Int.ofNat 99175301, Int.negSucc 35869852, Int.negSucc 4698704, Int.negSucc 1491678, Int.negSucc 62297, Int.negSucc 839, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 596880266486871, Int.ofNat 1181030047944630, Int.negSucc 1172027472249122, Int.ofNat 1128277356328193, Int.negSucc 1066899742961432, Int.ofNat 947416796527245, Int.negSucc 777382529277977, Int.ofNat 532108099714388,
    Int.negSucc 222705116444918, Int.negSucc 128467478878476, Int.ofNat 488950555841250, Int.negSucc 769126038762083, Int.ofNat 931620666703161, Int.negSucc 869366853385503, Int.ofNat 627149672255564, Int.negSucc 200338826940536,
    Int.negSucc 226727857239028, Int.ofNat 544725856970552, Int.negSucc 609603266969973, Int.ofNat 410224580502220, Int.negSucc 94024798647081, Int.negSucc 217820212049669, Int.ofNat 324491453673321, Int.negSucc 279148013861936,
    Int.ofNat 118652992635015, Int.ofNat 74864199298064, Int.negSucc 188310553767562, Int.ofNat 220503717431301, Int.negSucc 74544516589360, Int.negSucc 135106591135003, Int.ofNat 199833681864011, Int.negSucc 85236797209898,
    Int.negSucc 114385568996540, Int.ofNat 167121320524839, Int.negSucc 20369319848624, Int.negSucc 119524835106609, Int.ofNat 93716684738846, Int.ofNat 51203539350195, Int.negSucc 95505918273123, Int.negSucc 13476540381812,
    Int.ofNat 62257113108705, Int.ofNat 1940367450919, Int.negSucc 28518880431932, Int.negSucc 688108273351, Int.ofNat 8757480640224, Int.ofNat 974088954444, Int.negSucc 1437531187596, Int.negSucc 683167253992,
    Int.negSucc 43020407278, Int.ofNat 229519056787, Int.ofNat 81341240103, Int.negSucc 25858830427, Int.negSucc 21503636697, Int.negSucc 2619418042, Int.ofNat 2554860021, Int.ofNat 503552783,
    Int.ofNat 244038913, Int.negSucc 65246385, Int.negSucc 9287264, Int.negSucc 3285837, Int.negSucc 140435, Int.negSucc 1926, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51367989150345, Int.negSucc 73152662127674, Int.ofNat 38641801630328, Int.ofNat 54859920531365, Int.negSucc 148993876995284, Int.ofNat 296010434638795, Int.negSucc 426171687453459, Int.ofNat 583319812624528,
    Int.negSucc 682745137305444, Int.ofNat 755629720069065, Int.negSucc 717856927636986, Int.ofNat 600372712540012, Int.negSucc 366564584020029, Int.ofNat 73893824376372, Int.ofNat 221965115353940, Int.negSucc 451153555449784,
    Int.ofNat 512215904468879, Int.negSucc 424128804173783, Int.ofNat 173422823296893, Int.ofNat 86189460413335, Int.negSucc 280472009968114, Int.ofNat 318906367206241, Int.negSucc 204102678862192, Int.ofNat 33912898351982,
    Int.ofNat 144855227897181, Int.negSucc 226497625569646, Int.ofNat 178290935944693, Int.negSucc 16195725390237, Int.negSucc 173460678159471, Int.ofNat 218193064713823, Int.negSucc 52519837942317, Int.negSucc 152032805827543,
    Int.ofNat 180135757106309, Int.negSucc 28231395659433, Int.negSucc 153095952855239, Int.ofNat 137719339011335, Int.ofNat 78822281551613, Int.negSucc 137335587117116, Int.negSucc 29387224927414, Int.ofNat 83567521819842,
    Int.ofNat 9986935692476, Int.negSucc 33632817493503, Int.negSucc 4618203771705, Int.ofNat 7752466846917, Int.ofNat 2702669059358, Int.negSucc 39442569313, Int.negSucc 1243304499046, Int.negSucc 628273099952,
    Int.ofNat 318740733101, Int.ofNat 220776021252, Int.negSucc 16707583924, Int.negSucc 41252809305, Int.negSucc 8243287058, Int.ofNat 3326350147, Int.ofNat 1130026234, Int.ofNat 543566706,
    Int.negSucc 111469275, Int.negSucc 17383871, Int.negSucc 6867288, Int.negSucc 300312, Int.negSucc 4197, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 326266368393699, Int.negSucc 654688106213925, Int.ofNat 664226779608098, Int.negSucc 673982257737645, Int.ofNat 678791656016468, Int.negSucc 671722648850576, Int.ofNat 636563393912786, Int.negSucc 573378333490880,
    Int.ofNat 458069123998076, Int.negSucc 309778114038587, Int.ofNat 109620937575855, Int.ofNat 91747807981426, Int.negSucc 293376308006364, Int.ofNat 423426829821540, Int.negSucc 471180338127956, Int.ofNat 399732010489930,
    Int.negSucc 229570476501712, Int.ofNat 15671175761954, Int.ofNat 186311378234485, Int.negSucc 284858997054248, Int.ofNat 269575376450867, Int.negSucc 147322968694754, Int.negSucc 26980666228392, Int.ofNat 154700180269236,
    Int.negSucc 209681094337581, Int.ofNat 136751934535291, Int.ofNat 28632876644463, Int.negSucc 154313900602981, Int.ofNat 184323802997837, Int.negSucc 35009730009572, Int.negSucc 153183759977045, Int.ofNat 145265931317788,
    Int.negSucc 19194102015889, Int.negSucc 122622005125340, Int.ofNat 135954854410818, Int.ofNat 61366029247683, Int.negSucc 134986834254854, Int.negSucc 23220777041950, Int.ofNat 74560281557621, Int.ofNat 9864330179590,
    Int.negSucc 22088121614500, Int.negSucc 6159027285606, Int.negSucc 618413500748, Int.ofNat 3793093555586, Int.ofNat 3875732963821, Int.negSucc 1580142060055, Int.negSucc 1838242309223, Int.ofNat 310643354922,
    Int.ofNat 462449718069, Int.ofNat 24562159456, Int.negSucc 68993647940, Int.negSucc 19782945327, Int.ofNat 3305498481, Int.ofNat 2252149315, Int.ofNat 1114621379, Int.negSucc 178657259,
    Int.negSucc 30837932, Int.negSucc 13630145, Int.negSucc 609801, Int.negSucc 8685, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 170655831884958, Int.ofNat 330443872702342, Int.negSucc 304495641617994, Int.ofNat 256356923644632, Int.negSucc 189119708346398, Int.ofNat 101138916408016, Int.ofNat 8771782647632, Int.negSucc 127962177486144,
    Int.ofNat 261016148685072, Int.negSucc 372506745701054, Int.ofNat 471483427809105, Int.negSucc 502021951637498, Int.ofNat 486819124727964, Int.negSucc 375291655084378, Int.ofNat 217733266136582, Int.negSucc 10095872504793,
    Int.negSucc 181766028820890, Int.ofNat 305286537270493, Int.negSucc 346243152399950, Int.ofNat 248227175511257, Int.negSucc 105087671598780, Int.negSucc 87538307200637, Int.ofNat 210228554219724, Int.negSucc 221365377610600,
    Int.ofNat 146193886221534, Int.ofNat 44571956224077, Int.negSucc 159213559246680, Int.ofNat 172598689756565, Int.negSucc 65853447342761, Int.negSucc 125917276623368, Int.ofNat 141238308098403, Int.negSucc 38405338930797,
    Int.negSucc 66245914406526, Int.ofNat 124515862424216, Int.negSucc 5001020163351, Int.negSucc 97613862064214, Int.ofNat 20755552584887, Int.ofNat 30766956539189, Int.negSucc 9692230702826, Int.ofNat 11672189694879,
    Int.negSucc 126169139185, Int.negSucc 19274470402607, Int.ofNat 2417131859224, Int.ofNat 11278311056851, Int.negSucc 1159759803770, Int.negSucc 3876778068140, Int.ofNat 73212992285, Int.ofNat 825974149561,
    Int.ofNat 123788489717, Int.negSucc 102171106375, Int.negSucc 40602805958, Int.ofNat 1264910523, Int.ofNat 4088046965, Int.ofNat 2125265469, Int.negSucc 268122903, Int.negSucc 51879848,
    Int.negSucc 25713423, Int.negSucc 1176818, Int.negSucc 17080, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 218780761599051, Int.ofNat 458955309617805, Int.negSucc 457792159160888, Int.ofNat 495991165993690, Int.negSucc 506444406094094, Int.ofNat 544730491540645, Int.negSucc 544921719385297, Int.ofNat 551544497430004,
    Int.negSucc 508319639337519, Int.ofNat 443908965700932, Int.negSucc 329742903008817, Int.ofNat 176308124842494, Int.negSucc 7254923165764, Int.negSucc 186392640598507, Int.ofNat 318702602655833, Int.negSucc 426478435886931,
    Int.ofNat 399066013394173, Int.negSucc 313902646104686, Int.ofNat 120350987933250, Int.ofNat 86347042264278, Int.negSucc 243606493136233, Int.ofNat 330073800402296, Int.negSucc 237848032635903, Int.ofNat 90525334879271,
    Int.ofNat 121875895522452, Int.negSucc 248794971118573, Int.ofNat 199058381606208, Int.negSucc 65235706669293, Int.negSucc 140879498424192, Int.ofNat 200108088839538, Int.negSucc 79329366529242, Int.negSucc 57193633620384,
    Int.ofNat 147335328450376, Int.negSucc 79637252537592, Int.negSucc 64272377893189, Int.ofNat 95753554798637, Int.negSucc 30943193818419, Int.negSucc 53416907364340, Int.ofNat 64034644449001, Int.ofNat 17741977126218,
    Int.negSucc 48349279023094, Int.negSucc 3346467858260, Int.ofNat 22496263037303, Int.ofNat 636312467900, Int.negSucc 6825171919718, Int.negSucc 548365526662, Int.ofNat 1308736895115, Int.ofNat 310406418372,
    Int.negSucc 134202264766, Int.negSucc 74376000179, Int.negSucc 4619535866, Int.ofNat 6851933664, Int.ofNat 3792416436, Int.negSucc 375688116, Int.negSucc 82822831, Int.negSucc 46141916,
    Int.negSucc 2160154, Int.negSucc 31956, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 171540638101178, Int.negSucc 346329865343653, Int.ofNat 317310691487432, Int.negSucc 295031883636009, Int.ofNat 234080735251928, Int.negSucc 181915545740958, Int.ofNat 82228458866386, Int.ofNat 714937692953,
    Int.negSucc 133633787167665, Int.ofNat 230145138178106, Int.negSucc 360781124248400, Int.ofNat 422706298991117, Int.negSucc 479903623692593, Int.ofNat 440991091825766, Int.negSucc 355503800870807, Int.ofNat 193915487581469,
    Int.ofNat 13127066037765, Int.negSucc 196428437779469, Int.ofNat 358409396978993, Int.negSucc 374343729662945, Int.ofNat 306595124848206, Int.negSucc 105434315770734, Int.negSucc 120718237307250, Int.ofNat 275411623835018,
    Int.negSucc 319506857092189, Int.ofNat 165510808946643, Int.ofNat 51063156283915, Int.negSucc 228225677654371, Int.ofNat 252237934807607, Int.negSucc 76762439756330, Int.negSucc 128136042362744, Int.ofNat 204551266626068,
    Int.negSucc 103181700610837, Int.negSucc 74399419922392, Int.ofNat 169461650594853, Int.negSucc 78499665989036, Int.negSucc 113043662664772, Int.ofNat 120985658866807, Int.ofNat 47554463849455, Int.negSucc 83941037448414,
    Int.negSucc 14472973915902, Int.ofNat 36795943778473, Int.ofNat 4255198048483, Int.negSucc 10562910261778, Int.negSucc 1680378728649, Int.ofNat 1878293726714, Int.ofNat 609321629625, Int.negSucc 154634176721,
    Int.negSucc 124188225162, Int.negSucc 16610677690, Int.ofNat 10695128443, Int.ofNat 6361796506, Int.negSucc 489272342, Int.negSucc 125538454, Int.negSucc 78814525, Int.negSucc 3774233,
    Int.negSucc 56922, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 174733978577504, Int.negSucc 367620547490009, Int.ofNat 366522970589841, Int.negSucc 398632749037843, Int.ofNat 409573795404417, Int.negSucc 443369868137523, Int.ofNat 451733374283141, Int.negSucc 463511458274328,
    Int.ofNat 444320963126966, Int.negSucc 401757433128810, Int.ofNat 327666989151764, Int.negSucc 207787180874113, Int.ofNat 74297760897043, Int.ofNat 99961326061366, Int.negSucc 239719630211576, Int.ofNat 371157884545472,
    Int.negSucc 407192330153380, Int.ofNat 370131944398991, Int.negSucc 231044871701265, Int.ofNat 22372307143705, Int.ofNat 179633189147465, Int.negSucc 335370288064527, Int.ofNat 344133282317518, Int.negSucc 215267810034993,
    Int.negSucc 6404910836237, Int.ofNat 229947677094221, Int.negSucc 307245385713111, Int.ofNat 198620815884719, Int.ofNat 18722253329267, Int.negSucc 229207476822274, Int.ofNat 242988737956704, Int.negSucc 46116266147153,
    Int.negSucc 133856245629097, Int.ofNat 201400303880014, Int.negSucc 82920146852653, Int.negSucc 168274239691094, Int.ofNat 162806485821419, Int.ofNat 83517073761388, Int.negSucc 118516846300918, Int.negSucc 30050808849901,
    Int.ofNat 52280414933504, Int.ofNat 9679938708499, Int.negSucc 14740251896182, Int.negSucc 3354421889984, Int.ofNat 2474445136461, Int.ofNat 1029917910507, Int.negSucc 151233012239, Int.negSucc 191335234475,
    Int.negSucc 36964216721, Int.ofNat 15637012329, Int.ofNat 10065131168, Int.negSucc 588072031, Int.negSucc 180757792, Int.negSucc 128221012, Int.negSucc 6280917, Int.negSucc 96596,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 123861406829374, Int.ofNat 252512751105701, Int.negSucc 228950258028091, Int.ofNat 214065454386856, Int.negSucc 168456555208376, Int.ofNat 129447297220812, Int.negSucc 57889998952544, Int.negSucc 8090001396400,
    Int.ofNat 101620272320104, Int.negSucc 185477782516101, Int.ofNat 276900581084086, Int.negSucc 345911392667675, Int.ofNat 384902951698814, Int.negSucc 384579363949841, Int.ofNat 316165589934188, Int.negSucc 208077949976854,
    Int.ofNat 36453314793013, Int.ofNat 132136715007636, Int.negSucc 282687890286838, Int.ofNat 358877080274491, Int.negSucc 312439036822362, Int.ofNat 183032423742621, Int.ofNat 42330302212862, Int.negSucc 228798387489823,
    Int.ofNat 311512114812106, Int.negSucc 260078886972360, Int.ofNat 30597396158426, Int.ofNat 168897810133888, Int.negSucc 269048339517547, Int.ofNat 203496563578208, Int.ofNat 63220219080176, Int.negSucc 206236923087229,
    Int.ofNat 169780435387390, Int.negSucc 37032409801887, Int.negSucc 196296959831608, Int.ofNat 172964189051681, Int.ofNat 115324056757163, Int.negSucc 143169310794771, Int.negSucc 47065892071210, Int.ofNat 66237034033175,
    Int.ofNat 16251321222609, Int.negSucc 18826117329230, Int.negSucc 5453190595054, Int.ofNat 3022613381556, Int.ofNat 1555695593556, Int.negSucc 113952460230, Int.negSucc 274133527896, Int.negSucc 67209704938,
    Int.ofNat 21506656108, Int.ofNat 15055789219, Int.negSucc 644714157, Int.negSucc 247353460, Int.negSucc 198789135, Int.negSucc 9961393, Int.negSucc 156258, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 139955309815202, Int.ofNat 272164282113733, Int.negSucc 290968746373124, Int.ofNat 291753419736196, Int.negSucc 318533561202039, Int.ofNat 319599714542276, Int.negSucc 344150705353626, Int.ofNat 330687794766677,
    Int.negSucc 334442757674195, Int.ofNat 287255484712256, Int.negSucc 247473880285890, Int.ofNat 154185129850535, Int.negSucc 60204334268292, Int.negSucc 61938905094638, Int.ofNat 181720788483643, Int.negSucc 266598078106993,
    Int.ofNat 332848415754360, Int.negSucc 292328340973695, Int.ofNat 225973811130251, Int.negSucc 53936148439560, Int.negSucc 108128313032915, Int.ofNat 242839128606870, Int.negSucc 312666503993204, Int.ofNat 207324152572406,
    Int.negSucc 72173337161667, Int.negSucc 146089248685546, Int.ofNat 267427092716663, Int.negSucc 199625427308600, Int.ofNat 80266437106733, Int.ofNat 158204626816410, Int.negSucc 238647375742108, Int.ofNat 87261708363829,
    Int.ofNat 38788158659199, Int.negSucc 184387765884771, Int.ofNat 146386040658569, Int.ofNat 132471490280764, Int.negSucc 150886029448860, Int.negSucc 61238986789426, Int.ofNat 75863727715367, Int.ofNat 22738537599622,
    Int.negSucc 22222849695492, Int.negSucc 7699083862223, Int.ofNat 3454336886363, Int.ofNat 2139238300803, Int.negSucc 39655478654, Int.negSucc 367196508758, Int.negSucc 107312954586, Int.ofNat 27919376215,
    Int.ofNat 21333442304, Int.negSucc 631104565, Int.negSucc 321844637, Int.negSucc 293844317, Int.negSucc 15064114, Int.negSucc 241085, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 74835663603835, Int.negSucc 158155876536343, Int.ofNat 137336460730056, Int.negSucc 130691465320369, Int.ofNat 97974692442943, Int.negSucc 71236569641075, Int.ofNat 26992549903822, Int.ofNat 23788358049592,
    Int.negSucc 74388510639160, Int.ofNat 145218073125353, Int.negSucc 185793136981978, Int.ofNat 255848460566936, Int.negSucc 256536646182940, Int.ofNat 286102347346500, Int.negSucc 217513494930713, Int.ofNat 168445002956715,
    Int.negSucc 40132500901930, Int.negSucc 76294843373029, Int.ofNat 178609179261424, Int.negSucc 268673283944612, Int.ofNat 225420811789736, Int.negSucc 181165351897015, Int.ofNat 2934556924572, Int.ofNat 133410902126303,
    Int.negSucc 211879160068735, Int.ofNat 236522657658333, Int.negSucc 59291655634443, Int.negSucc 66667030767256, Int.ofNat 184267105981138, Int.negSucc 201249336028907, Int.negSucc 7004551533357, Int.ofNat 108390332314487,
    Int.negSucc 137178878135177, Int.ofNat 92225059857768, Int.ofNat 129210877337938, Int.negSucc 139323027490368, Int.negSucc 68645279260791, Int.ofNat 79113310699604, Int.ofNat 27684695137373, Int.negSucc 24409187088449,
    Int.negSucc 9703892658647, Int.ofNat 3726136990959, Int.ofNat 2706381674750, Int.ofNat 64404653724, Int.negSucc 461597577111, Int.negSucc 155005079605, Int.ofNat 34306010623, Int.ofNat 28677874607,
    Int.negSucc 527273491, Int.negSucc 398383803, Int.negSucc 414302790, Int.negSucc 21731564, Int.negSucc 354930, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 100398559040729, Int.negSucc 172926452388716, Int.ofNat 207378256365345, Int.negSucc 183661565197362, Int.ofNat 223511779653131, Int.negSucc 198500710954264, Int.ofNat 237471755806574, Int.negSucc 203005154944066,
    Int.ofNat 228340815406841, Int.negSucc 175603158977687, Int.ofNat 169869068042167, Int.negSucc 96103745113228, Int.ofNat 46677469825323, Int.ofNat 32783925447666, Int.negSucc 115603708240328, Int.ofNat 158875284130692,
    Int.negSucc 228107853604747, Int.ofNat 185019257663657, Int.negSucc 177915147474980, Int.ofNat 51786199482963, Int.ofNat 39633644076672, Int.negSucc 136454256157603, Int.ofNat 213587127280536, Int.negSucc 143826893854239,
    Int.ofNat 99083673810371, Int.ofNat 64682815253546, Int.negSucc 157875179028130, Int.ofNat 136110154149751, Int.negSucc 108408855019359, Int.negSucc 72577281688895, Int.ofNat 141020903245048, Int.negSucc 73700408548318,
    Int.ofNat 29434598680005, Int.ofNat 107225569848188, Int.negSucc 111732189259079, Int.negSucc 67328619020380, Int.ofNat 75325366395823, Int.ofNat 29904892469664, Int.negSucc 25061637449250, Int.negSucc 11071562961545,
    Int.ofNat 3828003282087, Int.ofNat 3170416818418, Int.ofNat 180370494916, Int.negSucc 546109816631, Int.negSucc 205607494377, Int.ofNat 39996658979, Int.ofNat 36617251115, Int.negSucc 330775780,
    Int.negSucc 469391573, Int.negSucc 557383713, Int.negSucc 29918129, Int.negSucc 498821, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 41514026387869, Int.ofNat 99544057843603, Int.negSucc 75985839889484, Int.ofNat 82118102909037, Int.negSucc 53658258428367, Int.ofNat 44680243570650, Int.negSucc 13759231046092, Int.negSucc 14779385830657,
    Int.ofNat 42846364456828, Int.negSucc 90919360469561, Int.ofNat 105181023551053, Int.negSucc 162157088259441, Int.ofNat 146228139385046, Int.negSucc 187399906232747, Int.ofNat 128518043979382, Int.negSucc 123824751559380,
    Int.ofNat 33885049701855, Int.ofNat 24723206515600, Int.negSucc 90930369334680, Int.ofNat 160847612424111, Int.negSucc 131895756133283, Int.ofNat 139779493334352, Int.negSucc 21627607318682, Int.negSucc 45826246972942,
    Int.ofNat 110359739557420, Int.negSucc 155379210323442, Int.ofNat 53350517403839, Int.negSucc 6206239836607, Int.negSucc 90763780004436, Int.ofNat 127531913917436, Int.negSucc 16565293425688, Int.negSucc 22200506763757,
    Int.ofNat 74492286500951, Int.negSucc 75614746559801, Int.negSucc 58063378344623, Int.ofNat 65403454181831, Int.ofNat 28915967198711, Int.negSucc 24117435360134, Int.negSucc 11518668176615, Int.ofNat 3778011623112,
    Int.ofNat 3452976320704, Int.ofNat 283763073797, Int.negSucc 609340098261, Int.negSucc 252581988132, Int.ofNat 44340851086, Int.ofNat 44452735604, Int.negSucc 62969076, Int.negSucc 526809416,
    Int.negSucc 715752366, Int.negSucc 39320786, Int.negSucc 669471, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 61187562027335, Int.ofNat 94564245185308, Int.negSucc 126418128666405, Int.ofNat 100210073270800, Int.negSucc 136495961110757, Int.ofNat 108078518427692, Int.negSucc 145951397189355, Int.ofNat 110759592554287,
    Int.negSucc 142859701539158, Int.ofNat 97193353647899, Int.negSucc 111908172351886, Int.ofNat 56792303652830, Int.negSucc 42826391424255, Int.negSucc 10083621331213, Int.ofNat 53249499864333, Int.negSucc 78719837992182,
    Int.ofNat 129702429773901, Int.negSucc 100439182499094, Int.ofNat 120255127990832, Int.negSucc 40329969755914, Int.ofNat 6569130885128, Int.ofNat 59124938188505, Int.negSucc 111715126979270, Int.ofNat 80752259447094,
    Int.negSucc 84291029858781, Int.negSucc 14929174411388, Int.ofNat 60626123265622, Int.negSucc 70066114855214, Int.ofNat 81910996113779, Int.ofNat 19222175914172, Int.negSucc 50446772230832, Int.ofNat 41200428212475,
    Int.negSucc 39808703180216, Int.negSucc 43886070630274, Int.ofNat 51489802939019, Int.ofNat 25096424477841, Int.negSucc 21769092745539, Int.negSucc 10964484640349, Int.ofNat 3607226611453, Int.ofNat 3504891838490,
    Int.ofNat 350717049885, Int.negSucc 642210968907, Int.negSucc 288795540975, Int.ofNat 46831531506, Int.ofNat 51347908039, Int.ofNat 231349917, Int.negSucc 563701509, Int.negSucc 877519650,
    Int.negSucc 49349121, Int.negSucc 858296, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22979446508262, Int.negSucc 66105739133905, Int.ofNat 42456877138117, Int.negSucc 56667880457793, Int.ofNat 31341381478990, Int.negSucc 36200953550517, Int.ofNat 11406942273277, Int.negSucc 3148111790570,
    Int.negSucc 17144972527200, Int.ofNat 40476320489150, Int.negSucc 49389406636221, Int.ofNat 84232628404008, Int.negSucc 72696333309660, Int.ofNat 106708249578203, Int.negSucc 68780093090406, Int.ofNat 83004793479914,
    Int.negSucc 26779653547674, Int.ofNat 8397805708102, Int.ofNat 35188530032493, Int.negSucc 74289406741263, Int.ofNat 65021892073783, Int.negSucc 87202792320587, Int.ofNat 23388376028619, Int.negSucc 3452914916365,
    Int.negSucc 43180198253292, Int.ofNat 75242892792074, Int.negSucc 34075464878263, Int.ofNat 29463973066874, Int.ofNat 31161717583801, Int.negSucc 54168440655865, Int.ofNat 15278260661693, Int.negSucc 11412670353983,
    Int.negSucc 28710898038901, Int.ofNat 36288514729474, Int.ofNat 19507980269479, Int.negSucc 18404434814111, Int.negSucc 9553214672162, Int.ofNat 3344183624860, Int.ofNat 3319610420465, Int.ofNat 365802948049,
    Int.negSucc 640053946526, Int.negSucc 308195483902, Int.ofNat 47198084383, Int.ofNat 56471023842, Int.ofNat 492540870, Int.negSucc 575758838, Int.negSucc 1027372171, Int.negSucc 59157399,
    Int.negSucc 1051413, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30432574677581, Int.negSucc 44547804587985, Int.ofNat 63427834171484, Int.negSucc 47632704366711, Int.ofNat 70124471787971, Int.negSucc 52241975192195, Int.ofNat 77679303633765, Int.negSucc 54958008808999,
    Int.ofNat 80024490244765, Int.negSucc 50553060008064, Int.ofNat 68874656097021, Int.negSucc 33661182474876, Int.ofNat 37415999181990, Int.negSucc 3311634875731, Int.negSucc 11763620630584, Int.ofNat 30829465453051,
    Int.negSucc 58417112113171, Int.ofNat 47310861886480, Int.negSucc 68563972814640, Int.ofNat 27399013546916, Int.negSucc 23529556546899, Int.negSucc 16830572852191, Int.ofNat 41494361494438, Int.negSucc 36679347919972,
    Int.ofNat 51484241421666, Int.negSucc 4184566582785, Int.negSucc 8603867751027, Int.ofNat 26488550185187, Int.negSucc 41097288486920, Int.negSucc 79474897644, Int.ofNat 6139480092211, Int.negSucc 15802246018297,
    Int.ofNat 22303116317075, Int.ofNat 13478384068394, Int.negSucc 14516454840203, Int.negSucc 7600461361836, Int.ofNat 3007492426093, Int.ofNat 2934304720956, Int.ofNat 327203126180, Int.negSucc 603662981696,
    Int.negSucc 307376273645, Int.ofNat 45445009636, Int.ofNat 59157963079, Int.ofNat 661349393, Int.negSucc 562235258, Int.negSucc 1148802754, Int.negSucc 67747386, Int.negSucc 1230922,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13223914420756, Int.ofNat 43121122604846, Int.negSucc 24957257420108, Int.ofNat 38953427561012, Int.negSucc 20159443720949, Int.ofNat 29615580297494, Int.negSucc 11336387737289, Int.ofNat 13821837037550,
    Int.ofNat 1769596892505, Int.negSucc 8357291711974, Int.ofNat 17488069967010, Int.negSucc 33041095857729, Int.ofNat 30732558895011, Int.negSucc 50684817121170, Int.ofNat 33370818133522, Int.negSucc 48283346768114,
    Int.ofNat 19116171824708, Int.negSucc 19210336733736, Int.negSucc 7308923416248, Int.ofNat 22708682648771, Int.negSucc 25799802410921, Int.ofNat 42594996528252, Int.negSucc 16343941160804, Int.ofNat 16883990954801,
    Int.ofNat 10424026542785, Int.negSucc 24285689413516, Int.ofNat 15454035062033, Int.negSucc 22191795423927, Int.negSucc 6105770225189, Int.ofNat 13265719535894, Int.negSucc 6836269865111, Int.ofNat 11250326768573,
    Int.ofNat 8149610497121, Int.negSucc 10605831709429, Int.negSucc 5488948281986, Int.ofNat 2609077733713, Int.ofNat 2418524576175, Int.ofNat 247031123251, Int.negSucc 538993417590, Int.negSucc 286500920793,
    Int.ofNat 41832035737, Int.ofNat 59052279397, Int.ofNat 696078407, Int.negSucc 526009603, Int.negSucc 1227039686, Int.negSucc 74129349, Int.negSucc 1377461, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11271794923967, Int.ofNat 16880553684193, Int.negSucc 24087767698504, Int.ofNat 18634635960819, Int.negSucc 28336048872009, Int.ofNat 21534004751509, Int.negSucc 33957713310077, Int.ofNat 24188610186010,
    Int.negSucc 38299924692535, Int.ofNat 24332731662033, Int.negSucc 37354860861465, Int.ofNat 19335503542840, Int.negSucc 27012250024885, Int.ofNat 7905969837400, Int.negSucc 6382402639184, Int.negSucc 7215566857174,
    Int.ofNat 17871418469645, Int.negSucc 17947200340055, Int.ofNat 31047429017893, Int.negSucc 15240528937233, Int.ofNat 20371376354490, Int.ofNat 135378046586, Int.negSucc 7186231452994, Int.ofNat 12000079077310,
    Int.negSucc 22085812598633, Int.ofNat 5652331573462, Int.negSucc 6220709113293, Int.negSucc 6332039946581, Int.ofNat 12985971816215, Int.negSucc 1838961724307, Int.ofNat 3810314028720, Int.ofNat 4182751090038,
    Int.negSucc 7093802827628, Int.negSucc 3557542332980, Int.ofNat 2163513501226, Int.ofNat 1854901623975, Int.ofNat 146735359262, Int.negSucc 455641507764, Int.negSucc 249247923836, Int.ofNat 36809209032,
    Int.ofNat 56181955417, Int.ofNat 585577635, Int.negSucc 472763943, Int.negSucc 1251973626, Int.negSucc 77507130, Int.negSucc 1473563, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7494360746988, Int.negSucc 25191239244008, Int.ofNat 14503599753463, Int.negSucc 23868738580847, Int.ofNat 12871579567351, Int.negSucc 20641709326084, Int.ofNat 9653967145706, Int.negSucc 14603090208781,
    Int.ofNat 4464269197432, Int.negSucc 5164889879027, Int.negSucc 2441917023043, Int.ofNat 6842765635655, Int.negSucc 9452967715555, Int.ofNat 18032195117543, Int.negSucc 13410928174128, Int.ofNat 22610139203922,
    Int.negSucc 11038426588468, Int.ofNat 15639871054620, Int.negSucc 2342601515876, Int.negSucc 811737373887, Int.ofNat 6656314548193, Int.negSucc 14511248600617, Int.ofNat 7520711436521, Int.negSucc 12066153781736,
    Int.ofNat 45113348814, Int.ofNat 2885013016183, Int.negSucc 4288860915671, Int.ofNat 9102454699121, Int.ofNat 218260482919, Int.negSucc 270848303442, Int.ofNat 1703915545650, Int.negSucc 4259776253371,
    Int.negSucc 2024465986673, Int.ofNat 1695542148791, Int.ofNat 1318912043495, Int.ofNat 49681709456, Int.negSucc 364618317207, Int.negSucc 201806525800, Int.ofNat 30929643109, Int.ofNat 50950314278,
    Int.ofNat 353081552, Int.negSucc 409571018, Int.negSucc 1220288492, Int.negSucc 77440150, Int.negSucc 1507053, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1885985198640, Int.negSucc 3522332105181, Int.ofNat 4581659328104, Int.negSucc 4459537571264, Int.ofNat 6911978769381, Int.negSucc 6157054071431, Int.ofNat 10372683986835, Int.negSucc 8163776148555,
    Int.ofNat 14049707832247, Int.negSucc 9642650327122, Int.ofNat 16322260583606, Int.negSucc 9437091212599, Int.ofNat 15110260488424, Int.negSucc 6578945748177, Int.ofNat 8996440104658, Int.negSucc 1305760787873,
    Int.negSucc 854769031664, Int.ofNat 4060027572403, Int.negSucc 9495954959702, Int.ofNat 5905147633895, Int.negSucc 10535416410892, Int.ofNat 2707581325038, Int.negSucc 2748315596246, Int.negSucc 1856711025147,
    Int.ofNat 5576456013625, Int.negSucc 2204905508107, Int.ofNat 4701969251074, Int.ofNat 640927126815, Int.negSucc 1836972269041, Int.ofNat 448876736524, Int.negSucc 2215105871368, Int.negSucc 964648317367,
    Int.ofNat 1240024572095, Int.ofNat 864113855118, Int.negSucc 25949473088, Int.negSucc 276098257388, Int.negSucc 151283233095, Int.ofNat 24761681863, Int.ofNat 44044685618, Int.ofNat 49332328,
    Int.negSucc 343362241, Int.negSucc 1136180597, Int.negSucc 73937145, Int.negSucc 1473563, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3578388795852, Int.ofNat 11921669711395, Int.negSucc 7095141136560, Int.ofNat 11797476801601, Int.negSucc 6824945148603, Int.ofNat 11264989230448, Int.negSucc 6112546228463, Int.ofNat 9816926270120,
    Int.negSucc 4663647312782, Int.ofNat 6914690511558, Int.negSucc 2319226365247, Int.ofNat 2392611759819, Int.ofNat 646832940376, Int.negSucc 2982875313357, Int.ofNat 3300888577381, Int.negSucc 7207450841250,
    Int.ofNat 4281526810572, Int.negSucc 7750853059238, Int.ofNat 2803553130375, Int.negSucc 3689118228532, Int.negSucc 90098211046, Int.ofNat 2155938662586, Int.negSucc 1778002985135, Int.ofNat 4500981964412,
    Int.negSucc 888563663050, Int.ofNat 1470420278660, Int.ofNat 454674869600, Int.negSucc 1908175704182, Int.negSucc 10641876698, Int.negSucc 917426645281, Int.negSucc 335614798588, Int.ofNat 834150361148,
    Int.ofNat 516263857416, Int.negSucc 71330608888, Int.negSucc 197737588618, Int.negSucc 104061911786, Int.ofNat 18815130527, Int.ofNat 36290890881, Int.negSucc 262425942, Int.negSucc 279731015,
    Int.negSucc 1010452303, Int.negSucc 67454309, Int.negSucc 1377461, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1221187517355, Int.negSucc 1240689326672, Int.ofNat 2112647396194, Int.negSucc 847825527244, Int.ofNat 1121592004626, Int.negSucc 78376037535, Int.negSucc 495721900054, Int.ofNat 989524657719,
    Int.negSucc 2554457463342, Int.ofNat 2144111425935, Int.negSucc 4581392067185, Int.ofNat 2997684698397, Int.negSucc 5773442968636, Int.ofNat 3072490321706, Int.negSucc 5250112512934, Int.ofNat 2096244194543,
    Int.negSucc 2713649321391, Int.ofNat 403922073838, Int.ofNat 801983429659, Int.negSucc 989630968922, Int.ofNat 3044608692104, Int.negSucc 1131029390413, Int.ofNat 2330804404014, Int.negSucc 280028949369,
    Int.negSucc 203855001560, Int.ofNat 214629039512, Int.negSucc 1353494942079, Int.negSucc 73908107938, Int.negSucc 218295364276, Int.negSucc 29190175270, Int.ofNat 506660102320, Int.ofNat 275974921146,
    Int.negSucc 87229921992, Int.negSucc 133889188503, Int.negSucc 64613005737, Int.ofNat 13488544387, Int.ofNat 28495313459, Int.negSucc 524015046, Int.negSucc 222339543, Int.negSucc 858248506,
    Int.negSucc 58798380, Int.negSucc 1230922, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1045413707388, Int.negSucc 3681350417831, Int.ofNat 2142596956074, Int.negSucc 3858468156019, Int.ofNat 2267590796829, Int.negSucc 4109295004033, Int.ofNat 2375232640492, Int.negSucc 4226187747551,
    Int.ofNat 2324506326399, Int.negSucc 3925008130575, Int.ofNat 1965373062610, Int.negSucc 2948688343216, Int.ofNat 1229958912098, Int.negSucc 1270484334653, Int.ofNat 249831586826, Int.ofNat 683614517156,
    Int.negSucc 604610771073, Int.ofNat 2039323940056, Int.negSucc 907957308032, Int.ofNat 1983590698201, Int.negSucc 572918597121, Int.ofNat 631690819729, Int.negSucc 58440553799, Int.negSucc 696748026899,
    Int.ofNat 93097515079, Int.negSucc 730849652298, Int.negSucc 11158454011, Int.ofNat 74074678075, Int.ofNat 76596768899, Int.ofNat 270090730524, Int.ofNat 126806961731, Int.negSucc 81124264948,
    Int.negSucc 85714960825, Int.negSucc 35019614392, Int.ofNat 9039737511, Int.ofNat 21315078474, Int.negSucc 696374070, Int.negSucc 172941797, Int.negSucc 696086222, Int.negSucc 48962888,
    Int.negSucc 1051413, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1199964154832, Int.ofNat 1453608857185, Int.negSucc 2320734864581, Int.ofNat 1364815641723, Int.negSucc 2065248036895, Int.ofNat 1169575929572, Int.negSucc 1592384852161, Int.ofNat 847369078370,
    Int.negSucc 877041233159, Int.ofNat 403522338062, Int.ofNat 27401822327, Int.negSucc 97115188912, Int.ofNat 928936453277, Int.negSucc 517580260502, Int.ofNat 1502471235753, Int.negSucc 695377690034,
    Int.ofNat 1437883977244, Int.negSucc 558760075372, Int.ofNat 719957473482, Int.negSucc 233112375630, Int.negSucc 184606908503, Int.ofNat 20604196533, Int.negSucc 589890827431, Int.ofNat 67610232461,
    Int.negSucc 287856004375, Int.ofNat 46063944114, Int.ofNat 138683404164, Int.ofNat 82439335814, Int.ofNat 119556899334, Int.ofNat 44789572082, Int.negSucc 63027999402, Int.negSucc 51941655031,
    Int.negSucc 15200498303, Int.ofNat 5579513389, Int.ofNat 15182847228, Int.negSucc 766005212, Int.negSucc 131829360, Int.negSucc 538974226, Int.negSucc 38943136, Int.negSucc 858296,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48902177927, Int.ofNat 148155079840, Int.ofNat 60926506075, Int.ofNat 272068197753, Int.negSucc 44797667735, Int.ofNat 499319212308, Int.negSucc 202004590762, Int.ofNat 779919473604,
    Int.negSucc 375355171387, Int.ofNat 1025380864851, Int.negSucc 510337235153, Int.ofNat 1116873994444, Int.negSucc 546581029818, Int.ofNat 950675654727, Int.negSucc 450675306091, Int.ofNat 521424177522,
    Int.negSucc 253547154277, Int.negSucc 8281291079, Int.negSucc 51884847534, Int.negSucc 354555545486, Int.ofNat 58714554172, Int.negSucc 328253899879, Int.ofNat 72811186468, Int.negSucc 58404457336,
    Int.ofNat 63109404363, Int.ofNat 107684375867, Int.ofNat 54029077998, Int.ofNat 37608677042, Int.ofNat 6195668404, Int.negSucc 41880071300, Int.negSucc 29892015397, Int.negSucc 3589938019,
    Int.ofNat 3086953490, Int.ofNat 10292778937, Int.negSucc 743062249, Int.negSucc 98425124, Int.negSucc 398297716, Int.negSucc 29576831, Int.negSucc 669471, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 401691621019, Int.negSucc 413066019969, Int.ofNat 807242872343, Int.negSucc 425321539246, Int.ofNat 809717143038, Int.negSucc 439931075852, Int.ofNat 785365358837, Int.negSucc 439079980129,
    Int.ofNat 699758023356, Int.negSucc 402573057025, Int.ofNat 525752511789, Int.negSucc 318084836212, Int.ofNat 268384547434, Int.negSucc 193332405640, Int.negSucc 13675504309, Int.negSucc 60794801909,
    Int.negSucc 216330967607, Int.ofNat 36376994959, Int.negSucc 249977428226, Int.ofNat 74903034976, Int.negSucc 126250179418, Int.ofNat 69792385279, Int.ofNat 21378649239, Int.ofNat 50797691603,
    Int.ofNat 58000906244, Int.ofNat 24660077850, Int.ofNat 1898097320, Int.negSucc 7929331134, Int.negSucc 23551047907, Int.negSucc 16454094914, Int.ofNat 2046204461, Int.ofNat 1441886942,
    Int.ofNat 6636291578, Int.negSucc 653391679, Int.negSucc 71794851, Int.negSucc 280827245, Int.negSucc 21443782, Int.negSucc 498821, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 150326978743, Int.ofNat 375497874042, Int.negSucc 293994543844, Int.ofNat 343847930807, Int.negSucc 272701525765, Int.ofNat 278628074938, Int.negSucc 233901278748, Int.ofNat 179980273283,
    Int.negSucc 176162367039, Int.ofNat 56876782015, Int.negSucc 103434706350, Int.negSucc 66946525899, Int.negSucc 27532304431, Int.negSucc 154641165982, Int.ofNat 34179943793, Int.negSucc 172114174877,
    Int.ofNat 67219778318, Int.negSucc 115191718801, Int.ofNat 69614909764, Int.negSucc 26385994399, Int.ofNat 52568717407, Int.ofNat 28708365356, Int.ofNat 29075953538, Int.ofNat 21707671173,
    Int.ofNat 5550332546, Int.negSucc 8010365513, Int.negSucc 10378831216, Int.negSucc 10558773667, Int.negSucc 8776737832, Int.ofNat 3924636573, Int.ofNat 466904155, Int.ofNat 4065973605,
    Int.negSucc 528396366, Int.negSucc 50963503, Int.negSucc 188840404, Int.negSucc 14836423, Int.negSucc 354930, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1875356026, Int.negSucc 83959332079, Int.negSucc 4900286614, Int.negSucc 71764345053, Int.negSucc 29118644894, Int.negSucc 48585469554, Int.negSucc 63333854429, Int.negSucc 17436905124,
    Int.negSucc 97651712259, Int.ofNat 16265757737, Int.negSucc 118905953615, Int.ofNat 45096004263, Int.negSucc 115092228392, Int.ofNat 61784320086, Int.negSucc 83111089194, Int.ofNat 62658379567,
    Int.negSucc 35249508429, Int.ofNat 49956105417, Int.ofNat 4097101063, Int.ofNat 30396394517, Int.ofNat 15618271961, Int.ofNat 10947311120, Int.ofNat 3897206562, Int.negSucc 3342629352,
    Int.negSucc 6848033712, Int.negSucc 8501904700, Int.negSucc 2912220332, Int.negSucc 4628301312, Int.ofNat 3826401198, Int.negSucc 30646299, Int.ofNat 2364860724, Int.negSucc 396340334,
    Int.negSucc 35040242, Int.negSucc 121054877, Int.negSucc 9791741, Int.negSucc 241085, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7304200904, Int.negSucc 73037082199, Int.ofNat 18601662933, Int.negSucc 78312000257, Int.ofNat 29585156175, Int.negSucc 86007259641, Int.ofNat 44659718830, Int.negSucc 91109311945,
    Int.ofNat 59436213382, Int.negSucc 88145869193, Int.ofNat 69056863390, Int.negSucc 73975285556, Int.ofNat 69857291775, Int.negSucc 50680219354, Int.ofNat 61041683512, Int.negSucc 26151648767,
    Int.ofNat 45197863380, Int.negSucc 9989020889, Int.ofNat 26978156670, Int.negSucc 5969498678, Int.ofNat 10938872444, Int.negSucc 8069589458, Int.ofNat 346558088, Int.negSucc 6885892304,
    Int.negSucc 3311816207, Int.negSucc 1078258866, Int.negSucc 1844435857, Int.ofNat 2485673201, Int.negSucc 106739323, Int.ofNat 1289771034, Int.negSucc 255643097, Int.negSucc 21177978,
    Int.negSucc 73883546, Int.negSucc 6161593, Int.negSucc 156258, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r1_e0_M : List (List Int) := c2_LHB_2_r1_e0_p0 ++ c2_LHB_2_r1_e0_p1 ++ c2_LHB_2_r1_e0_p2 ++ c2_LHB_2_r1_e0_p3 ++ c2_LHB_2_r1_e0_p4 ++ c2_LHB_2_r1_e0_p5 ++ c2_LHB_2_r1_e0_p6
private def c2_LHB_2_r1_e0 : List (List Int) × Nat := (c2_LHB_2_r1_e0_M, 1035102746630810)
private def c2_LHB_2_r1 : List (List (List Int) × Nat) := [c2_LHB_2_r1_e0]

private def c2_LHB_2_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 67657006336169937995, Int.negSucc 112537544061782871728, Int.ofNat 59105918296740818085, Int.negSucc 7160896103890364126, Int.negSucc 19205995666371825174, Int.ofNat 18534205930900763257, Int.negSucc 5786792071868301375, Int.negSucc 4007622467543960971,
    Int.ofNat 5819663526246695324, Int.negSucc 2919556300572952927, Int.negSucc 27324235387689239, Int.ofNat 1126622369169726040, Int.negSucc 922032769196420499, Int.ofNat 440092444234378217, Int.negSucc 148063061707343375, Int.ofNat 41677633224389677,
    Int.negSucc 11897798051297516, Int.ofNat 2551218399263503, Int.ofNat 314642024900067, Int.negSucc 365805746444252, Int.negSucc 59883898750419, Int.ofNat 128777147541533, Int.negSucc 8605899264613, Int.negSucc 42886585279795,
    Int.ofNat 11557726785942, Int.ofNat 17847254478504, Int.negSucc 9372249380063, Int.negSucc 7897317215836, Int.ofNat 7544751780526, Int.negSucc 1506827971230, Int.negSucc 4221613469779, Int.ofNat 3125609985137,
    Int.negSucc 452554795724, Int.ofNat 789892807750, Int.ofNat 3278242986033, Int.negSucc 1947553113708, Int.negSucc 870790351813, Int.ofNat 880676100127, Int.negSucc 4236416495365, Int.negSucc 1675504080924,
    Int.ofNat 6665052411415, Int.ofNat 3827974254310, Int.negSucc 5008000455344, Int.negSucc 4617287225504, Int.ofNat 1897568823942, Int.ofNat 3444440966573, Int.ofNat 132962986838, Int.negSucc 1657900530408,
    Int.negSucc 649010059443, Int.ofNat 436143133037, Int.ofNat 417980053574, Int.ofNat 25243539225, Int.negSucc 129411870243, Int.negSucc 67650477533, Int.ofNat 7860315968, Int.ofNat 21451806265,
    Int.ofNat 7882789481, Int.negSucc 1223997600, Int.negSucc 2531419083, Int.negSucc 1071614255, Int.negSucc 61824410, Int.ofNat 167267518, Int.ofNat 102695921, Int.ofNat 33997001,
    Int.ofNat 2680471, Int.negSucc 2406841, Int.negSucc 1953399, Int.negSucc 758824, Int.negSucc 245390, Int.negSucc 60693, Int.negSucc 13488, Int.negSucc 2467,
    Int.negSucc 412, Int.negSucc 58, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 66504844134033034398, Int.ofNat 102354531113581019414, Int.negSucc 32679218720124647888, Int.negSucc 28980051555254284057, Int.ofNat 50134305756656342183, Int.negSucc 33777755853502042930, Int.ofNat 6033500930810984028, Int.ofNat 10580395495896073823,
    Int.negSucc 11492980676485605958, Int.ofNat 4875409165275349882, Int.ofNat 670706440890236669, Int.negSucc 2383497671891092769, Int.ofNat 1760969828019646812, Int.negSucc 790668938857690723, Int.ofNat 252771828188701169, Int.negSucc 69389935301149516,
    Int.ofNat 20018853942908115, Int.negSucc 4005105102080922, Int.negSucc 869774604523219, Int.ofNat 694427145713051, Int.ofNat 165147176853691, Int.negSucc 252524643535662, Int.ofNat 1787542759886, Int.ofNat 100380805318728,
    Int.negSucc 28643396485866, Int.negSucc 29979643013113, Int.ofNat 18321851228404, Int.ofNat 5018524941116, Int.negSucc 6470284345342, Int.negSucc 7592212642058, Int.ofNat 2938095048460, Int.ofNat 5457547907518,
    Int.negSucc 6484965588651, Int.ofNat 3777992970760, Int.ofNat 9147171657368, Int.negSucc 6189166619981, Int.negSucc 2720685302939, Int.ofNat 3613985622012, Int.negSucc 8522390885690, Int.negSucc 4467030272657,
    Int.ofNat 13931019442457, Int.ofNat 8055846411028, Int.negSucc 10674513940355, Int.negSucc 9202308883418, Int.ofNat 4212306507812, Int.ofNat 6734776544358, Int.ofNat 116837045965, Int.negSucc 3212385733337,
    Int.negSucc 1294034242588, Int.ofNat 846201141735, Int.ofNat 859714625616, Int.ofNat 42424945290, Int.negSucc 267510375381, Int.negSucc 128509805590, Int.ofNat 15451633466, Int.ofNat 42165463115,
    Int.ofNat 16227256154, Int.negSucc 2757604223, Int.negSucc 5062674422, Int.negSucc 2091370362, Int.negSucc 121545662, Int.ofNat 329686465, Int.ofNat 212034479, Int.ofNat 62404921,
    Int.ofNat 7260649, Int.negSucc 5652848, Int.negSucc 3643637, Int.negSucc 1572551, Int.negSucc 469628, Int.negSucc 123087, Int.negSucc 25931, Int.negSucc 4949,
    Int.negSucc 791, Int.negSucc 115, Int.negSucc 15, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 64744321647853406925, Int.ofNat 128002039723515214167, Int.negSucc 118499394033246174903, Int.ofNat 93095166752148360635, Int.negSucc 53658394499263093478, Int.ofNat 14060408493661973733, Int.ofNat 10726409105544344244, Int.negSucc 16338941279491232425,
    Int.ofNat 9941063928095457652, Int.negSucc 1836740405810299812, Int.negSucc 2315665572157202802, Int.ofNat 2614148723964568700, Int.negSucc 1464172428731382687, Int.ofNat 529082164265676008, Int.negSucc 136169864190896788, Int.ofNat 34166168061867501,
    Int.negSucc 10731690474570686, Int.ofNat 1208193431041252, Int.ofNat 1475568093522549, Int.negSucc 583248576569831, Int.negSucc 263921265824287, Int.ofNat 237112615694533, Int.ofNat 30476308895838, Int.negSucc 90172697976661,
    Int.ofNat 7190929564373, Int.ofNat 41126126867431, Int.negSucc 14071980325620, Int.negSucc 18884200115697, Int.ofNat 13732273073355, Int.negSucc 1553328725626, Int.negSucc 7882072100012, Int.ofNat 5400115498587,
    Int.negSucc 864099451407, Int.ofNat 2301078916364, Int.ofNat 6131208697403, Int.negSucc 4336181862985, Int.negSucc 1354084979839, Int.ofNat 1629672230568, Int.negSucc 8763613817763, Int.negSucc 2758600909469,
    Int.ofNat 13681074740253, Int.ofNat 7025095800521, Int.negSucc 10435662520908, Int.negSucc 8863353466410, Int.ofNat 4153108431325, Int.ofNat 6785287994270, Int.ofNat 55281591907, Int.negSucc 3342562688146,
    Int.negSucc 1216164151736, Int.ofNat 916643766285, Int.ofNat 820245043045, Int.ofNat 27748526404, Int.negSucc 261825307183, Int.negSucc 129803225911, Int.ofNat 18741853600, Int.ofNat 42930999773,
    Int.ofNat 14971033839, Int.negSucc 2829599483, Int.negSucc 5045119182, Int.negSucc 2059447694, Int.negSucc 84242985, Int.ofNat 340077982, Int.ofNat 201068906, Int.ofNat 64668339,
    Int.ofNat 4371758, Int.negSucc 5006618, Int.negSucc 3833092, Int.negSucc 1473887, Int.negSucc 468682, Int.negSucc 115248, Int.negSucc 25265, Int.negSucc 4595,
    Int.negSucc 756, Int.negSucc 106, Int.negSucc 13, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 121666489684353143011, Int.negSucc 217754848946118021365, Int.ofNat 151671702449552882887, Int.negSucc 71556010981200291520, Int.ofNat 6104640229310995134, Int.ofNat 27861129677521972485, Int.negSucc 31466167205046566044, Int.ofNat 18567515335678432908,
    Int.negSucc 4356392224457323232, Int.negSucc 3212539530144476311, Int.ofNat 4266990281204521547, Int.negSucc 2512176254763712993, Int.ofNat 859810078433465328, Int.negSucc 133104084376036628, Int.negSucc 13237858793047761, Int.ofNat 4886797829027558,
    Int.ofNat 775328071603847, Int.ofNat 2043360365656580, Int.negSucc 2014632316180814, Int.ofNat 271408014760667, Int.ofNat 432354824016796, Int.negSucc 190026167758539, Int.negSucc 90530380165796, Int.ofNat 101743109344738,
    Int.ofNat 3693480627157, Int.negSucc 37962810110335, Int.ofNat 6725064295846, Int.ofNat 11197452113916, Int.negSucc 3256174780136, Int.negSucc 11288506600965, Int.ofNat 3072284631334, Int.ofNat 6987811022620,
    Int.negSucc 6816510408273, Int.ofNat 3692636774333, Int.ofNat 8986808275031, Int.negSucc 6389687585318, Int.negSucc 2611026518929, Int.ofNat 3144892983219, Int.negSucc 8578052674976, Int.negSucc 3332923020571,
    Int.ofNat 14313826778284, Int.ofNat 6922059807335, Int.negSucc 11389741563487, Int.negSucc 8555708638791, Int.ofNat 4921288551236, Int.ofNat 6565182027274, Int.negSucc 333030573291, Int.negSucc 3266780217302,
    Int.negSucc 1109689806337, Int.ofNat 926521755489, Int.ofNat 822095975329, Int.ofNat 1512300264, Int.negSucc 273598332856, Int.negSucc 118126374701, Int.ofNat 22026757675, Int.ofNat 41932394795,
    Int.ofNat 14570340604, Int.negSucc 3429481681, Int.negSucc 5040557968, Int.negSucc 1922903236, Int.negSucc 40975213, Int.ofNat 338175254, Int.ofNat 203031142, Int.ofNat 56364054,
    Int.ofNat 4983821, Int.negSucc 5838598, Int.negSucc 3556764, Int.negSucc 1465667, Int.negSucc 431785, Int.negSucc 109947, Int.negSucc 22900, Int.negSucc 4254,
    Int.negSucc 671, Int.negSucc 95, Int.negSucc 12, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 59747121437397266286, Int.ofNat 92455561369061281354, Int.negSucc 27906075758771672756, Int.negSucc 36804623604233788429, Int.ofNat 70029722122182920850, Int.negSucc 64758162263886603081, Int.ofNat 36963776051314000239, Int.negSucc 8946953298572436560,
    Int.negSucc 6272776847634163106, Int.ofNat 8721963903208939567, Int.negSucc 5186715189341695502, Int.ofNat 1581261155231879399, Int.ofNat 56255831009116527, Int.negSucc 294958781321021659, Int.ofNat 133914646549169872, Int.negSucc 28011170323314071,
    Int.ofNat 5741102616464195, Int.negSucc 4778659270993039, Int.ofNat 2127134060113770, Int.ofNat 263373670248006, Int.negSucc 582397689878015, Int.ofNat 89035890297874, Int.ofNat 160966586127972, Int.negSucc 76160651400916,
    Int.negSucc 42959483089325, Int.ofNat 48743830956042, Int.ofNat 2779834372856, Int.negSucc 25512042210903, Int.ofNat 7924843384239, Int.ofNat 2270533939229, Int.negSucc 5347637858934, Int.ofNat 2820265044459,
    Int.negSucc 1041296306015, Int.ofNat 4513967927399, Int.ofNat 4910202720390, Int.negSucc 5674993264878, Int.negSucc 238627753634, Int.ofNat 1253423424440, Int.negSucc 9505308269403, Int.negSucc 969318254604,
    Int.ofNat 14568358104967, Int.ofNat 5063004096207, Int.negSucc 11572804494240, Int.negSucc 7653374841010, Int.ofNat 5174403754377, Int.ofNat 6396769103853, Int.negSucc 569974694504, Int.negSucc 3381318899411,
    Int.negSucc 962333289120, Int.ofNat 1035579322356, Int.ofNat 766085032117, Int.negSucc 38492702745, Int.negSucc 267970166096, Int.negSucc 112581609197, Int.ofNat 27221716497, Int.ofNat 42553222856,
    Int.ofNat 12570661797, Int.negSucc 3885086014, Int.negSucc 4950055195, Int.negSucc 1804877409, Int.ofNat 25917225, Int.ofNat 352266855, Int.ofNat 187448784, Int.ofNat 55012597,
    Int.ofNat 1672249, Int.negSucc 5472671, Int.negSucc 3601413, Int.negSucc 1343990, Int.negSucc 406795, Int.negSucc 98258, Int.negSucc 20674, Int.negSucc 3693,
    Int.negSucc 583, Int.negSucc 80, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 40167143513291002147, Int.ofNat 92409911150143404259, Int.negSucc 115873240293241563873, Int.ofNat 124525401029944921720, Int.negSucc 102816829387339905505, Int.ofNat 58585431390458604218, Int.negSucc 14292064793668929798, Int.negSucc 11962074721463553116,
    Int.ofNat 17455508085929930300, Int.negSucc 11251569027743045959, Int.ofNat 3707761179476636827, Int.ofNat 284392649988244280, Int.negSucc 1045864459806129933, Int.ofNat 586490569152756466, Int.negSucc 168270953861781114, Int.ofNat 26208046485260787,
    Int.negSucc 8792734998502084, Int.ofNat 6639050505495492, Int.negSucc 1462517171415734, Int.negSucc 1030671309402628, Int.ofNat 661103384831070, Int.ofNat 85243461050727, Int.negSucc 232040846229175, Int.ofNat 51592687790707,
    Int.ofNat 68223500483966, Int.negSucc 36190124013015, Int.negSucc 20625167379024, Int.ofNat 18038722613009, Int.ofNat 5906289313296, Int.negSucc 16964282624199, Int.ofNat 1847893416033, Int.ofNat 9624245918212,
    Int.negSucc 6580620868725, Int.ofNat 3339266929924, Int.ofNat 8116359702613, Int.negSucc 6449156810797, Int.negSucc 2234504728921, Int.ofNat 1946345711213, Int.negSucc 8469761918147, Int.negSucc 861895655478,
    Int.ofNat 14693332848817, Int.ofNat 4442372251171, Int.negSucc 12503490818212, Int.negSucc 7059684904365, Int.ofNat 6183913706740, Int.ofNat 6081911351169, Int.negSucc 1198086558738, Int.negSucc 3302813611127,
    Int.negSucc 728706188652, Int.ofNat 1062803815123, Int.ofNat 731848405537, Int.negSucc 76592835437, Int.negSucc 279178894755, Int.negSucc 96344036811, Int.ofNat 33839333653, Int.ofNat 40707115209,
    Int.ofNat 11204368051, Int.negSucc 4599001853, Int.negSucc 4904342646, Int.negSucc 1586303561, Int.ofNat 103995880, Int.ofNat 347226881, Int.ofNat 183588462, Int.ofNat 44988410,
    Int.ofNat 1014085, Int.negSucc 6040998, Int.negSucc 3343151, Int.negSucc 1263877, Int.negSucc 362200, Int.negSucc 87106, Int.negSucc 17715, Int.negSucc 3114,
    Int.negSucc 479, Int.negSucc 64, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 79565708149354560916, Int.negSucc 156178416979088922297, Int.ofNat 142095059163484721711, Int.negSucc 108837415922621091328, Int.ofNat 59076083284864734248, Int.negSucc 9092314106939416331, Int.negSucc 22852227989328710080, Int.ofNat 30264890841533645257,
    Int.negSucc 20925953937063020225, Int.ofNat 7957849349269469434, Int.ofNat 151880094631845312, Int.negSucc 2378293274487729190, Int.ofNat 1643924344692742618, Int.negSucc 591589013135487603, Int.ofNat 106029719974199560, Int.negSucc 11175840220776823,
    Int.ofNat 12326888016468336, Int.negSucc 7424972864157432, Int.negSucc 141216199410507, Int.ofNat 1808249209543168, Int.negSucc 502522486548802, Int.negSucc 335222907956321, Int.ofNat 270772767434238, Int.ofNat 25720547223851,
    Int.negSucc 113822145602444, Int.ofNat 31136182667067, Int.ofNat 34076429903700, Int.negSucc 25885765777104, Int.negSucc 5761560101080, Int.ofNat 5733626544770, Int.ofNat 1249432175370, Int.negSucc 1030752465641,
    Int.negSucc 2296834760592, Int.ofNat 8080561423542, Int.ofNat 3154256409832, Int.negSucc 7831286268293, Int.ofNat 1361468934134, Int.ofNat 689495434752, Int.negSucc 10232485164056, Int.ofNat 1975027911710,
    Int.ofNat 15436916396742, Int.ofNat 1649900681643, Int.negSucc 13010519042964, Int.negSucc 5373443880191, Int.ofNat 6661778811778, Int.ofNat 5512814514634, Int.negSucc 1566714660873, Int.negSucc 3310408772892,
    Int.negSucc 521558589663, Int.ofNat 1183962212291, Int.ofNat 655160682334, Int.negSucc 140158731677, Int.negSucc 268942948959, Int.negSucc 82218946744, Int.ofNat 39255648079, Int.ofNat 40510085029,
    Int.ofNat 8594640975, Int.negSucc 5333362599, Int.negSucc 4667015077, Int.negSucc 1379138975, Int.ofNat 182156390, Int.ofNat 358988182, Int.ofNat 163259308, Int.ofNat 40153703,
    Int.negSucc 1977268, Int.negSucc 5915878, Int.negSucc 3193074, Int.negSucc 1135787, Int.negSucc 317590, Int.negSucc 74357, Int.negSucc 14607, Int.negSucc 2527,
    Int.negSucc 371, Int.negSucc 49, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 43807974982897048365, Int.ofNat 79633576485084568737, Int.negSucc 55949891758257515027, Int.ofNat 20255797506087798363, Int.ofNat 16750767987934894838, Int.negSucc 40960240875422624027, Int.ofNat 44409007612244247486, Int.negSucc 31106174592390310736,
    Int.ofNat 12945276716487887152, Int.negSucc 203693296464588618, Int.negSucc 4251749270034426928, Int.ofNat 3464838642734690516, Int.negSucc 1490589514646111037, Int.ofNat 325052466409345017, Int.negSucc 10260161591597034, Int.ofNat 8172253165990042,
    Int.negSucc 18629764924926565, Int.ofNat 5876195969083031, Int.ofNat 2692147935681417, Int.negSucc 2261581679486256, Int.ofNat 54195894467707, Int.ofNat 597144633287794, Int.negSucc 233119705116298, Int.negSucc 115119250155982,
    Int.ofNat 126035254700737, Int.ofNat 8613338559601, Int.negSucc 58930926471603, Int.ofNat 12014664576833, Int.ofNat 22497111559485, Int.negSucc 19294845493666, Int.negSucc 2782394581713, Int.ofNat 11586943244740,
    Int.negSucc 4117604874424, Int.ofNat 2710417690701, Int.ofNat 5444758107118, Int.negSucc 5834377237554, Int.negSucc 1244949138653, Int.negSucc 357258932726, Int.negSucc 7801380763706, Int.ofNat 3176788690860,
    Int.ofNat 14298304082446, Int.ofNat 345247793879, Int.negSucc 13331767711272, Int.negSucc 4398785560928, Int.ofNat 7623133962655, Int.ofNat 5029700265488, Int.negSucc 2360074045888, Int.negSucc 3178114929586,
    Int.negSucc 150250333915, Int.ofNat 1201752624795, Int.ofNat 566244091119, Int.negSucc 181060818665, Int.negSucc 271925848641, Int.negSucc 62377206945, Int.ofNat 47866658191, Int.ofNat 37201763725,
    Int.ofNat 6213806700, Int.negSucc 5909785535, Int.negSucc 4502376583, Int.negSucc 1097168192, Int.ofNat 279440247, Int.ofNat 343556223, Int.ofNat 152281241, Int.ofNat 29895659,
    Int.negSucc 3564595, Int.negSucc 5996863, Int.negSucc 2954987, Int.negSucc 993688, Int.negSucc 272919, Int.negSucc 60299, Int.negSucc 11801, Int.negSucc 1906,
    Int.negSucc 281, Int.negSucc 34, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_2_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 10016224692882044747, Int.ofNat 24744597670140566244, Int.negSucc 36986902646316831205, Int.ofNat 50935653793382479233, Int.negSucc 58242213583828817130, Int.ofNat 52778230283643331821, Int.negSucc 35616874560804584986, Int.ofNat 14826351154642912392,
    Int.ofNat 544857795639635150, Int.negSucc 6666363907976119567, Int.ofNat 5878144783623733063, Int.negSucc 2872421149651356002, Int.ofNat 739918724212594049, Int.negSucc 10676933404122559, Int.negSucc 25765060965504939, Int.negSucc 28838112665192237,
    Int.ofNat 22188035393382871, Int.negSucc 295366456834993, Int.negSucc 5347887463177176, Int.ofNat 1833362328816209, Int.ofNat 712007499549308, Int.negSucc 772459724324666, Int.ofNat 94879181246390, Int.ofNat 233748359664145,
    Int.negSucc 129261446196684, Int.negSucc 43276742779469, Int.ofNat 62462991531547, Int.negSucc 3112287214084, Int.negSucc 25651636595649, Int.ofNat 2299324319502, Int.ofNat 12987467334958, Int.negSucc 3909998728347,
    Int.negSucc 5555339348218, Int.ofNat 11853482168963, Int.ofNat 1475340420466, Int.negSucc 10231254279954, Int.ofNat 2772492648140, Int.ofNat 8742687033, Int.negSucc 9987707282352, Int.ofNat 5760561169813,
    Int.ofNat 15224996079960, Int.negSucc 3113407825656, Int.negSucc 13921979998657, Int.negSucc 1848280370950, Int.ofNat 8173903523715, Int.ofNat 3875956012947, Int.negSucc 2791219304120, Int.negSucc 2947780432054,
    Int.ofNat 98127125620, Int.ofNat 1282065479359, Int.ofNat 467102751402, Int.negSucc 257766781284, Int.negSucc 252365844719, Int.negSucc 38839870197, Int.ofNat 51344562879, Int.ofNat 35169475651,
    Int.ofNat 3333244608, Int.negSucc 6689907804, Int.negSucc 4064290504, Int.negSucc 808945666, Int.ofNat 343652542, Int.ofNat 344433308, Int.ofNat 128381742, Int.ofNat 22342492,
    Int.negSucc 5484339, Int.negSucc 5978508, Int.negSucc 2612664, Int.negSucc 871139, Int.negSucc 219014, Int.negSucc 48933, Int.negSucc 8718, Int.negSucc 1434,
    Int.negSucc 189, Int.negSucc 24, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 31918197476806602600, Int.negSucc 63883168263900104972, Int.ofNat 62858485669142335218, Int.negSucc 57881885530066910241, Int.ofNat 46390804387449730954, Int.negSucc 28915287475390531143, Int.ofNat 10099901773251806540, Int.ofNat 3857108784994682018,
    Int.negSucc 9527978489716887591, Int.ofNat 8289122957750222243, Int.negSucc 4362346313014459989, Int.ofNat 1261050517682830438, Int.negSucc 10168820143210136, Int.negSucc 102719455497082095, Int.negSucc 25946230138303743, Int.ofNat 51258542092406329,
    Int.negSucc 13296639008480279, Int.negSucc 8305870940909556, Int.ofNat 6250591042750592, Int.negSucc 249255724166870, Int.negSucc 1475336121711583, Int.ofNat 687807713359459, Int.ofNat 160150674491395, Int.negSucc 317161666426078,
    Int.ofNat 68523289057516, Int.ofNat 107655178106941, Int.negSucc 72629485938225, Int.negSucc 22035237132788, Int.ofNat 37417453889027, Int.negSucc 9099339870871, Int.negSucc 10206868907973, Int.ofNat 8824366220192,
    Int.ofNat 1910030174186, Int.ofNat 2593566515202, Int.negSucc 230190539097, Int.negSucc 4247662752338, Int.ofNat 816879439892, Int.negSucc 3843543728919, Int.negSucc 6125878327343, Int.ofNat 8609523108083,
    Int.ofNat 12088850240700, Int.negSucc 5332985539548, Int.negSucc 12826927065973, Int.negSucc 375289494705, Int.ofNat 8567578396482, Int.ofNat 3142439800469, Int.negSucc 3541232862977, Int.negSucc 2705359012137,
    Int.ofNat 570643503488, Int.ofNat 1259154402263, Int.ofNat 311194601921, Int.negSucc 289026043640, Int.negSucc 236917493841, Int.negSucc 17979892748, Int.ofNat 59176964440, Int.ofNat 30142028132,
    Int.ofNat 128707592, Int.negSucc 6849291482, Int.negSucc 3694681099, Int.negSucc 508676952, Int.ofNat 435023383, Int.ofNat 313842387, Int.ofNat 110049441, Int.ofNat 13740684,
    Int.negSucc 7405089, Int.negSucc 5480345, Int.negSucc 2384104, Int.negSucc 696616, Int.negSucc 180315, Int.negSucc 35587, Int.negSucc 6578, Int.negSucc 943,
    Int.negSucc 130, Int.negSucc 14, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 20824329576362976759, Int.ofNat 39801076750547348154, Int.negSucc 34120169973204012335, Int.ofNat 24585340369700539799, Int.negSucc 12241245988696213473, Int.negSucc 173053712550684890, Int.ofNat 9035699394996055229, Int.negSucc 12015028813395994699,
    Int.ofNat 9752005037997182209, Int.negSucc 5271476752978379161, Int.ofNat 1616429317363708816, Int.ofNat 18111749294551841, Int.negSucc 207626155129347788, Int.negSucc 7332749666743831, Int.ofNat 90824701943158663, Int.negSucc 41113229204245236,
    Int.negSucc 7885397202729549, Int.ofNat 14046749895298088, Int.negSucc 3602594255413835, Int.negSucc 2012648200478773, Int.ofNat 1798033515892456, Int.negSucc 290029007543504, Int.negSucc 435038344267381, Int.ofNat 327736069567271,
    Int.ofNat 24458549789240, Int.negSucc 145096849761201, Int.ofNat 37094129327416, Int.ofNat 48851207139321, Int.negSucc 34599112733967, Int.negSucc 14991681319007, Int.ofNat 24937668313741, Int.negSucc 1425829960595,
    Int.negSucc 10081837858352, Int.ofNat 12813137927732, Int.ofNat 591305307335, Int.negSucc 11259375468496, Int.ofNat 2814029875236, Int.negSucc 795485413687, Int.negSucc 7326541356887, Int.ofNat 9523626988914,
    Int.ofNat 12395878185590, Int.negSucc 8488506336546, Int.negSucc 13035562247972, Int.ofNat 2700694243784, Int.ofNat 8939616990775, Int.ofNat 1366683758200, Int.negSucc 3919715774881, Int.negSucc 2115340845824,
    Int.ofNat 820026111631, Int.ofNat 1224425750153, Int.ofNat 196939634929, Int.negSucc 356025107887, Int.negSucc 205779009393, Int.ofNat 12742389871, Int.ofNat 58539527551, Int.ofNat 25382633127,
    Int.negSucc 2419672004, Int.negSucc 7329641027, Int.negSucc 3069005294, Int.negSucc 174510701, Int.ofNat 459716842, Int.ofNat 296169521, Int.ofNat 85844949, Int.ofNat 4979881,
    Int.negSucc 7744740, Int.negSucc 5413310, Int.negSucc 1917050, Int.negSucc 589206, Int.negSucc 129768, Int.negSucc 27132, Int.negSucc 4242, Int.negSucc 648,
    Int.negSucc 73, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2626714189543918034, Int.negSucc 3949540645332493726, Int.ofNat 310333836704849326, Int.ofNat 4777332418963346983, Int.negSucc 9762550824520982404, Int.ofNat 12779832182209797651, Int.negSucc 12566431520251617443, Int.ofNat 9392248748642566785,
    Int.negSucc 5030727476244673062, Int.ofNat 1542427412380394447, Int.ofNat 95458553691874917, Int.negSucc 288317858940679571, Int.ofNat 4871953030935645, Int.ofNat 136762525983756261, Int.negSucc 81090371203867922, Int.negSucc 2107298806286179,
    Int.ofNat 24917072701910233, Int.negSucc 10678065361847354, Int.negSucc 1728060904990748, Int.ofNat 3470412077163471, Int.negSucc 1239096206929801, Int.negSucc 341284722094768, Int.ofNat 633507327729450, Int.negSucc 223260387148691,
    Int.negSucc 160306180109617, Int.ofNat 169866052086832, Int.negSucc 5110419734559, Int.negSucc 70600588673497, Int.ofNat 24979765922121, Int.ofNat 17636838496907, Int.negSucc 12403269431055, Int.negSucc 2959137232584,
    Int.ofNat 9773473969685, Int.ofNat 4672783759957, Int.negSucc 8744022528873, Int.negSucc 2281640704401, Int.ofNat 4062446179193, Int.negSucc 7555216863097, Int.negSucc 3178234486371, Int.ofNat 14145545584151,
    Int.ofNat 7176129741042, Int.negSucc 11642571497501, Int.negSucc 9838516846601, Int.ofNat 4677666479533, Int.ofNat 8107949452603, Int.ofNat 355642044152, Int.negSucc 4262402938850, Int.negSucc 1728603456167,
    Int.ofNat 1274859931456, Int.ofNat 1134558571138, Int.negSucc 14050341720, Int.negSucc 363606969070, Int.negSucc 163796412196, Int.ofNat 29989914591, Int.ofNat 61686037600, Int.ofNat 19148193385,
    Int.negSucc 5828475306, Int.negSucc 6871484149, Int.negSucc 2458391312, Int.ofNat 74745359, Int.ofNat 514919701, Int.ofNat 252067120, Int.ofNat 62200756, Int.negSucc 152622,
    Int.negSucc 9333646, Int.negSucc 4441351, Int.negSucc 1695855, Int.negSucc 421976, Int.negSucc 100869, Int.negSucc 17234, Int.negSucc 2933, Int.negSucc 357,
    Int.negSucc 44, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5707966017964948305, Int.negSucc 11693282760918633351, Int.ofNat 12318406531197880224, Int.negSucc 12728644270709647763, Int.ofNat 12213221827948596335, Int.negSucc 10298985349258454111, Int.ofNat 7163903170097052767, Int.negSucc 3710854589173382980,
    Int.ofNat 1066518088101526652, Int.ofNat 174557778340039213, Int.negSucc 277640222882277010, Int.negSucc 23750643206372758, Int.ofNat 183330082399970508, Int.negSucc 119544744775665629, Int.ofNat 5221542057435560, Int.ofNat 37832507331536869,
    Int.negSucc 21499695586297823, Int.negSucc 122019022409429, Int.ofNat 5778676937112958, Int.negSucc 2865304090309747, Int.ofNat 49954158376602, Int.ofNat 852091793361794, Int.negSucc 591296010534985, Int.negSucc 525646560516,
    Int.ofNat 272538893825959, Int.negSucc 128264950127321, Int.negSucc 74273674453913, Int.ofNat 86892227173648, Int.negSucc 4866312984207, Int.negSucc 38719769852605, Int.ofNat 22965433952550, Int.ofNat 8775265919925,
    Int.negSucc 11078601563056, Int.ofNat 6911142819599, Int.ofNat 278498645983, Int.negSucc 8263050499064, Int.ofNat 426576930072, Int.negSucc 1898766578857, Int.negSucc 977312540217, Int.ofNat 11724890323390,
    Int.ofNat 5519433562524, Int.negSucc 12741328255514, Int.negSucc 8963361492405, Int.ofNat 7255510565805, Int.ofNat 7947646216589, Int.negSucc 1717145676334, Int.negSucc 4423527599879, Int.negSucc 770717009831,
    Int.ofNat 1457806427236, Int.ofNat 918925630902, Int.negSucc 121856305526, Int.negSucc 387746548038, Int.negSucc 124244897120, Int.ofNat 60709492531, Int.ofNat 55727890222, Int.ofNat 11670886949,
    Int.negSucc 7295464065, Int.negSucc 6700483301, Int.negSucc 1757865304, Int.ofNat 385087857, Int.ofNat 485886910, Int.ofNat 213723896, Int.ofNat 42607446, Int.negSucc 8122366,
    Int.negSucc 8081863, Int.negSucc 4235339, Int.negSucc 1216671, Int.negSucc 338094, Int.negSucc 63398, Int.negSucc 12080, Int.negSucc 1589, Int.negSucc 217,
    Int.negSucc 20, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5017976411611207386, Int.ofNat 9846041880787407331, Int.negSucc 9223727159859433356, Int.ofNat 8059234474540531922, Int.negSucc 6314377738333286180, Int.ofNat 4169773917042283519, Int.negSucc 2066324371113678973, Int.ofNat 529650863581041398,
    Int.ofNat 156277900532578139, Int.negSucc 149406868207353686, Int.negSucc 99018125393548838, Int.ofNat 215976166474774576, Int.negSucc 135627573761420068, Int.ofNat 4741115954140369, Int.ofNat 51456076502798615, Int.negSucc 33539812029451781,
    Int.ofNat 2336589325671405, Int.ofNat 8677027481467830, Int.negSucc 5230328291550646, Int.ofNat 660765380522700, Int.ofNat 1019442075343434, Int.negSucc 988653944393311, Int.ofNat 339593022654815, Int.ofNat 248119532383514,
    Int.negSucc 313775963896887, Int.ofNat 34769921097442, Int.ofNat 121348803174052, Int.negSucc 64078736275492, Int.negSucc 31559522743254, Int.ofNat 40950525535542, Int.ofNat 3284821855069, Int.negSucc 20282975941991,
    Int.ofNat 12397912975051, Int.ofNat 9437425466027, Int.negSucc 16278532272997, Int.negSucc 1563974108865, Int.ofNat 7283230495905, Int.negSucc 8902134880884, Int.ofNat 843988386477, Int.ofNat 16764829470438,
    Int.negSucc 345975944449, Int.negSucc 16131769129521, Int.negSucc 3835448924846, Int.ofNat 9409077208884, Int.ofNat 5466629874479, Int.negSucc 2883390377504, Int.negSucc 3944218990780, Int.negSucc 268334290978,
    Int.ofNat 1691183253405, Int.ofNat 757921583089, Int.negSucc 334622275830, Int.negSucc 361856360203, Int.negSucc 57524805930, Int.ofNat 68710938975, Int.ofNat 50684358546, Int.ofNat 5688144384,
    Int.negSucc 9863836612, Int.negSucc 5646437948, Int.negSucc 983760264, Int.ofNat 513483901, Int.ofNat 481174403, Int.ofNat 165827130, Int.ofNat 18241503, Int.negSucc 8864739,
    Int.negSucc 8877085, Int.negSucc 3071239, Int.negSucc 1019598, Int.negSucc 211261, Int.negSucc 45393, Int.negSucc 6447, Int.negSucc 972, Int.negSucc 94,
    Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2188065253026527989, Int.negSucc 4190486552008974834, Int.ofNat 3650327380183455788, Int.negSucc 2819259604412186808, Int.ofNat 1833498824507813237, Int.negSucc 902878703149435650, Int.ofNat 248415289705513089, Int.ofNat 15342710330544165,
    Int.ofNat 33603686025539571, Int.negSucc 173595250381947983, Int.ofNat 210233441057073143, Int.negSucc 113668206716870043, Int.negSucc 10422542853598819, Int.ofNat 63244139094810042, Int.negSucc 41952278405735448, Int.ofNat 3824591583979260,
    Int.ofNat 11926785493657584, Int.negSucc 8057979447112269, Int.ofNat 1369621814776449, Int.ofNat 1232807583721404, Int.negSucc 1318609915318495, Int.ofNat 710335368247568, Int.ofNat 63347241618292, Int.negSucc 456469994951568,
    Int.ofNat 243007556894901, Int.ofNat 97903520378651, Int.negSucc 162931060936001, Int.ofNat 29361649343216, Int.ofNat 54840036326372, Int.negSucc 34655179626382, Int.negSucc 3883444906494, Int.ofNat 18134552532819,
    Int.negSucc 1341157268150, Int.negSucc 6233563467480, Int.negSucc 1626277508534, Int.ofNat 490526902246, Int.negSucc 3703294266804, Int.negSucc 3405691093642, Int.ofNat 8400404767019, Int.ofNat 10510855321647,
    Int.negSucc 5200480371170, Int.negSucc 13329285924221, Int.negSucc 1215546657679, Int.ofNat 9878755371095, Int.ofNat 4434562047601, Int.negSucc 4429997612339, Int.negSucc 3719505014408, Int.ofNat 824126712572,
    Int.ofNat 1728017507057, Int.ofNat 362142874671, Int.negSucc 402290074904, Int.negSucc 313946371197, Int.negSucc 19728837332, Int.ofNat 87924863683, Int.ofNat 40400980651, Int.negSucc 2886002766,
    Int.negSucc 9702410356, Int.negSucc 4675798709, Int.negSucc 401803444, Int.ofNat 712287617, Int.ofNat 407095569, Int.ofNat 113781350, Int.ofNat 7760326, Int.negSucc 14287116,
    Int.negSucc 6603012, Int.negSucc 2751267, Int.negSucc 636724, Int.negSucc 155900, Int.negSucc 23968, Int.negSucc 4000, Int.negSucc 415, Int.negSucc 47,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 639756168749692248, Int.ofNat 1202906744189522960, Int.negSucc 992290339350351173, Int.ofNat 703104715969446913, Int.negSucc 416608027651931450, Int.ofNat 213744747853421912, Int.negSucc 135529063944673998, Int.ofNat 153318307585040334,
    Int.negSucc 183652971409950185, Int.ofNat 152734384332353494, Int.negSucc 58541582216728166, Int.negSucc 34938373566958520, Int.ofNat 68030433236115159, Int.negSucc 41735631771060322, Int.ofNat 2153872075571943, Int.ofNat 15051577875797092,
    Int.negSucc 10567172462742602, Int.ofNat 1956489871471750, Int.ofNat 1576874622517169, Int.negSucc 1612411111860829, Int.ofNat 1006500392483548, Int.negSucc 248270437289163, Int.negSucc 435995626165059, Int.ofNat 480345484710596,
    Int.negSucc 44435985527478, Int.negSucc 226101831913021, Int.ofNat 124840345271266, Int.ofNat 46476528515232, Int.negSucc 80548061082819, Int.ofNat 20930070367488, Int.ofNat 32035166202701, Int.negSucc 24884475199564,
    Int.ofNat 2383064833012, Int.ofNat 12024733371822, Int.negSucc 15290092570034, Int.negSucc 3129382885812, Int.ofNat 7343623937156, Int.negSucc 4576708198687, Int.ofNat 5065001827799, Int.ofNat 12381611932593,
    Int.negSucc 8435094557944, Int.negSucc 15107218047703, Int.ofNat 4002707085442, Int.ofNat 11352729523853, Int.ofNat 749238911919, Int.negSucc 5398120492905, Int.negSucc 2252751621642, Int.ofNat 1314219109004,
    Int.ofNat 1533166192756, Int.ofNat 166453725436, Int.negSucc 525761986603, Int.negSucc 257939121309, Int.ofNat 53245213384, Int.ofNat 83013629022, Int.ofNat 26780961972, Int.negSucc 6630042391,
    Int.negSucc 10365139020, Int.negSucc 3354104648, Int.ofNat 328115066, Int.ofNat 689889247, Int.ofNat 340807823, Int.ofNat 76503718, Int.negSucc 11707013, Int.negSucc 11285277,
    Int.negSucc 6565939, Int.negSucc 1727861, Int.negSucc 489693, Int.negSucc 81786, Int.negSucc 15171, Int.negSucc 1681, Int.negSucc 210, Int.negSucc 14,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 203836668426208955, Int.negSucc 387240081331359761, Int.ofNat 333449493292887404, Int.negSucc 265747924710647667, Int.ofNat 206527170466299764, Int.negSucc 168614040583330581, Int.ofNat 145962537694113508, Int.negSucc 117258071856894018,
    Int.ofNat 65342525304894472, Int.ofNat 1815612911843584, Int.negSucc 52614357994045428, Int.ofNat 60575829361841025, Int.negSucc 31488519493949690, Int.negSucc 2887693237409853, Int.ofNat 17074300072128257, Int.negSucc 11640723782664500,
    Int.ofNat 2080870314984382, Int.ofNat 2019124371042729, Int.negSucc 1899924673318228, Int.ofNat 1186352488116922, Int.negSucc 553962632859268, Int.negSucc 273595436866079, Int.ofNat 679362482729412, Int.negSucc 314759497330944,
    Int.negSucc 197011645086383, Int.ofNat 256024043828241, Int.negSucc 32953009056623, Int.negSucc 98052513123601, Int.ofNat 59508499417053, Int.ofNat 21155840387914, Int.negSucc 34192662954235, Int.ofNat 8497862028567,
    Int.ofNat 17228748034460, Int.negSucc 17501995057327, Int.negSucc 7175090309019, Int.ofNat 11631314143693, Int.negSucc 5813911012293, Int.negSucc 4463816865298, Int.ofNat 16080660417783, Int.ofNat 4821943398765,
    Int.negSucc 15854939654700, Int.negSucc 8236545187270, Int.ofNat 8209718712603, Int.ofNat 8432682646643, Int.negSucc 1166851286492, Int.negSucc 5338261282340, Int.negSucc 1591384343232, Int.ofNat 2037157946832,
    Int.ofNat 1378325483752, Int.negSucc 283875990844, Int.negSucc 522739279017, Int.negSucc 138698682870, Int.ofNat 74877490636, Int.ofNat 80381788943, Int.ofNat 15881414143, Int.negSucc 13216574153,
    Int.negSucc 8680614079, Int.negSucc 1845325776, Int.ofNat 609580268, Int.ofNat 717556359, Int.ofNat 254216317, Int.ofNat 25537622, Int.negSucc 11799446, Int.negSucc 13524772,
    Int.negSucc 4181584, Int.negSucc 1405696, Int.negSucc 256373, Int.negSucc 53163, Int.negSucc 6302, Int.negSucc 859, Int.negSucc 62, Int.negSucc 5,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 82721813157113124, Int.ofNat 158962907086355807, Int.negSucc 141343318724262313, Int.ofNat 116883994843203187, Int.negSucc 89577254475407867, Int.ofNat 60581432242204435, Int.negSucc 28562761167927837, Int.negSucc 6120183817605797,
    Int.ofNat 36617903752060349, Int.negSucc 50866208669979193, Int.ofNat 41456723740349236, Int.negSucc 15441730478266487, Int.negSucc 8740381710591485, Int.ofNat 16957437205445733, Int.negSucc 10714176703243561, Int.ofNat 1651364615250886,
    Int.ofNat 2334129375459857, Int.negSucc 2100428982418987, Int.ofNat 1284102456367690, Int.negSucc 781949939028367, Int.negSucc 44204154011063, Int.ofNat 772402401344820, Int.negSucc 620154781817364, Int.negSucc 70779152211869,
    Int.ofNat 387793956744454, Int.negSucc 177867737615078, Int.negSucc 89876338230643, Int.ofNat 125609504133728, Int.negSucc 25613252901095, Int.negSucc 35458693726623, Int.ofNat 33791408582187, Int.negSucc 440217997501,
    Int.negSucc 13851485796497, Int.ofNat 3223787522828, Int.negSucc 1414555392770, Int.negSucc 4555539294545, Int.ofNat 1290913417835, Int.ofNat 5678904188652, Int.ofNat 7786704238272, Int.negSucc 696310776130,
    Int.negSucc 12951583416582, Int.negSucc 5974875485834, Int.ofNat 10144492647976, Int.ofNat 8032517494491, Int.negSucc 4299755640973, Int.negSucc 5584188588113, Int.ofNat 387712083762, Int.ofNat 2303058437730,
    Int.ofNat 726060459594, Int.negSucc 435345684110, Int.negSucc 474782494868, Int.negSucc 75038066815, Int.ofNat 122056318598, Int.ofNat 64642876967, Int.negSucc 1406574713, Int.negSucc 13346741798,
    Int.negSucc 7115964747, Int.negSucc 787404578, Int.ofNat 1044057402, Int.ofNat 585239341, Int.ofNat 154491809, Int.ofNat 9706861, Int.negSucc 22681218, Int.negSucc 8849547,
    Int.negSucc 3677552, Int.negSucc 738109, Int.negSucc 172497, Int.negSucc 21918, Int.negSucc 3268, Int.negSucc 248, Int.negSucc 22, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12831528852209380, Int.negSucc 22848361001799374, Int.ofNat 14983437133765679, Int.negSucc 3542432224215463, Int.negSucc 9613068937279132, Int.ofNat 22507552618256236, Int.negSucc 32718691445971945, Int.ofNat 37030674220252375,
    Int.negSucc 32343746833573194, Int.ofNat 18499040392520875, Int.negSucc 708278531043799, Int.negSucc 12253570146441634, Int.ofNat 14551643729261686, Int.negSucc 8279686550574999, Int.ofNat 884865650777550, Int.ofNat 2424027015181933,
    Int.negSucc 2235091676496157, Int.ofNat 1451783850333576, Int.negSucc 982650032882968, Int.ofNat 160097190024819, Int.ofNat 800698076233960, Int.negSucc 906993731056406, Int.ofNat 145579416972925, Int.ofNat 453646242933947,
    Int.negSucc 352818313186230, Int.negSucc 37697481233915, Int.ofNat 187588366645319, Int.negSucc 82975927148134, Int.negSucc 35108532293726, Int.ofNat 65950344865811, Int.negSucc 21266809075920, Int.negSucc 18728683366589,
    Int.ofNat 23336868760142, Int.negSucc 13009922780609, Int.negSucc 12316164095030, Int.ofNat 15032217067907, Int.negSucc 1350283338454, Int.negSucc 2683137192665, Int.ofNat 14004551022964, Int.negSucc 3954574376476,
    Int.negSucc 18610738135193, Int.ofNat 1574996267242, Int.ofNat 14024397225179, Int.ofNat 2435568648388, Int.negSucc 6382967379547, Int.negSucc 3418717116152, Int.ofNat 1259494014467, Int.ofNat 2125678579164,
    Int.ofNat 433206565700, Int.negSucc 705161165417, Int.negSucc 400454836133, Int.ofNat 64818893756, Int.ofNat 117613771293, Int.ofNat 40124744261, Int.negSucc 7927134063, Int.negSucc 15067137365,
    Int.negSucc 4846988431, Int.ofNat 609611240, Int.ofNat 982445219, Int.ofNat 460466605, Int.ofNat 94867901, Int.negSucc 25359799, Int.negSucc 15663166, Int.negSucc 8717107,
    Int.negSucc 1948221, Int.negSucc 518999, Int.negSucc 70850, Int.negSucc 11580, Int.negSucc 931, Int.negSucc 88, Int.negSucc 3, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11129914639725662, Int.negSucc 22736682646190181, Int.ofNat 23897762876685612, Int.negSucc 25013693432622444, Int.ofNat 25090162525916593, Int.negSucc 23095147908478974, Int.ofNat 18237376885651434, Int.negSucc 10406846129696868,
    Int.ofNat 799495844918912, Int.ofNat 7838699133863593, Int.negSucc 12200150639940831, Int.ofNat 10731745005539143, Int.negSucc 5289672328731062, Int.negSucc 54377433206952, Int.ofNat 2509071739983156, Int.negSucc 2447138979858597,
    Int.ofNat 1743759011013098, Int.negSucc 1121561372111250, Int.ofNat 175362157509295, Int.ofNat 909079480493292, Int.negSucc 1169119365832907, Int.ofNat 374254763589410, Int.ofNat 475503495253197, Int.negSucc 549723025347843,
    Int.ofNat 83227786275937, Int.ofNat 220853875334994, Int.negSucc 156750583332172, Int.negSucc 8097886085038, Int.ofNat 78021921756090, Int.negSucc 38409497346904, Int.negSucc 14087976121116, Int.ofNat 29534184456567,
    Int.negSucc 14732089664090, Int.negSucc 15765761656576, Int.ofNat 15736266276881, Int.negSucc 766749780340, Int.negSucc 7973843012106, Int.ofNat 14592130083423, Int.ofNat 6542794003383, Int.negSucc 16317308295315,
    Int.negSucc 9680664764205, Int.ofNat 8350285227457, Int.ofNat 10055270395568, Int.negSucc 362180137787, Int.negSucc 6563156067190, Int.negSucc 2610260530257, Int.ofNat 2570300478769, Int.ofNat 1995689134903,
    Int.negSucc 362162728531, Int.negSucc 729428956603, Int.negSucc 189176077732, Int.ofNat 101693857668, Int.ofNat 113275927558, Int.ofNat 22622874576, Int.negSucc 20125427452, Int.negSucc 12093041742,
    Int.negSucc 2042311484, Int.ofNat 991335488, Int.ofNat 1000995118, Int.ofNat 315260986, Int.ofNat 6519868, Int.negSucc 20295041, Int.negSucc 18506070, Int.negSucc 4694631,
    Int.negSucc 1449243, Int.negSucc 213253, Int.negSucc 38323, Int.negSucc 3260, Int.negSucc 329, Int.negSucc 11, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5206573685366763, Int.ofNat 10056350974329970, Int.negSucc 8927357722041642, Int.ofNat 6924385977229441, Int.negSucc 3975322737381519, Int.ofNat 213873678323447, Int.ofNat 3924354302044865, Int.negSucc 7594600953923934,
    Int.ofNat 9708802348539957, Int.negSucc 9338086139565819, Int.ofNat 6455249676361104, Int.negSucc 2279023389393753, Int.negSucc 1246267956364497, Int.ofNat 2858255321927999, Int.negSucc 2759247100675243, Int.ofNat 1966162000754470,
    Int.negSucc 1020757665016594, Int.negSucc 119814885188976, Int.ofNat 1162431589688872, Int.negSucc 1350548682752432, Int.ofNat 483761288232880, Int.ofNat 527127240712552, Int.negSucc 738655051957139, Int.ofNat 223099872928578,
    Int.ofNat 245860136565749, Int.negSucc 260925247585022, Int.ofNat 48740734479833, Int.ofNat 84420456396613, Int.negSucc 69975335558064, Int.ofNat 13491194595009, Int.ofNat 23923580831337, Int.negSucc 24658561551187,
    Int.negSucc 1056902131678, Int.ofNat 6078582770962, Int.negSucc 6622967677932, Int.ofNat 3021078613188, Int.ofNat 8081600170530, Int.ofNat 3305391627534, Int.negSucc 1588465050029, Int.negSucc 10870220217301,
    Int.negSucc 7197792502603, Int.ofNat 10408762488628, Int.ofNat 10313153362696, Int.negSucc 4967262266669, Int.negSucc 7403304813480, Int.ofNat 553820928600, Int.ofNat 3128508230842, Int.ofNat 886321269756,
    Int.negSucc 616625193841, Int.negSucc 629700562621, Int.negSucc 91818907442, Int.ofNat 179385134608, Int.ofNat 87909158425, Int.negSucc 8463224881, Int.negSucc 19441250102, Int.negSucc 8793113872,
    Int.negSucc 488636856, Int.ofNat 1637301070, Int.ofNat 748663557, Int.ofNat 137592090, Int.negSucc 6662980, Int.negSucc 34366862, Int.negSucc 10242605, Int.negSucc 3756300,
    Int.negSucc 598477, Int.negSucc 118721, Int.negSucc 10690, Int.negSucc 1157, Int.negSucc 41, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2426964126679589, Int.ofNat 5042992750427212, Int.negSucc 5570171814952995, Int.ofNat 6338131153939395, Int.negSucc 7144318384591874, Int.ofNat 7707146292090058, Int.negSucc 7670424738884891, Int.ofNat 6731507650652518,
    Int.negSucc 4777225106493147, Int.ofNat 2084909794480142, Int.ofNat 667835497031593, Int.negSucc 2637643632005263, Int.ofNat 3319293443589045, Int.negSucc 2838101520607622, Int.ofNat 1738636806837826, Int.negSucc 473764030273095,
    Int.negSucc 717144854551472, Int.ofNat 1486262715514026, Int.negSucc 1374934709615368, Int.ofNat 395896734810783, Int.ofNat 638034896592912, Int.negSucc 872605810295762, Int.ofNat 313548194895353, Int.ofNat 272730135848392,
    Int.negSucc 361039968413313, Int.ofNat 105716917816093, Int.ofNat 102525051835380, Int.negSucc 111313987378198, Int.ofNat 40205742858024, Int.ofNat 24873759213128, Int.negSucc 45216986248627, Int.ofNat 18167798576750,
    Int.ofNat 4351712500498, Int.negSucc 21777205678871, Int.ofNat 16095264755637, Int.ofNat 7873358891976, Int.negSucc 9560437330840, Int.ofNat 10177333605035, Int.negSucc 339393596224, Int.negSucc 19909819744763,
    Int.ofNat 1178272609066, Int.ofNat 17150096958442, Int.ofNat 2344588152439, Int.negSucc 8568123595505, Int.negSucc 3827425450615, Int.ofNat 1985430130723, Int.ofNat 2655408026246, Int.ofNat 438617941125,
    Int.negSucc 997509804970, Int.negSucc 516426462894, Int.ofNat 141208199550, Int.ofNat 167881057570, Int.ofNat 39747978025, Int.negSucc 16630344379, Int.negSucc 20311573682, Int.negSucc 5212502223,
    Int.ofNat 1716435225, Int.ofNat 1380537370, Int.ofNat 481962476, Int.ofNat 65891233, Int.negSucc 52801690, Int.negSucc 19905011, Int.negSucc 9029386, Int.negSucc 1567350,
    Int.negSucc 345019, Int.negSucc 32915, Int.negSucc 3805, Int.negSucc 139, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2659679107969069, Int.negSucc 5250679452205628, Int.ofNat 5033431935775956, Int.negSucc 4608291883836735, Int.ofNat 3913808013152120, Int.negSucc 2884515731314603, Int.ofNat 1527977905860171, Int.ofNat 60603093730267,
    Int.negSucc 1633398120421492, Int.ofNat 2857240144944977, Int.negSucc 3390134773552291, Int.ofNat 3090659775648609, Int.negSucc 2088715231529486, Int.ofNat 755744813141669, Int.ofNat 515877238545981, Int.negSucc 1406939433701047,
    Int.ofNat 1658085423947428, Int.negSucc 1138861382932008, Int.ofNat 80951027414811, Int.ofNat 814770673925778, Int.negSucc 934953646518405, Int.ofNat 328053628837884, Int.ofNat 306067104185974, Int.negSucc 431316375696171,
    Int.ofNat 153845887652124, Int.ofNat 112338182167433, Int.negSucc 141808421404001, Int.ofNat 53316923311184, Int.ofNat 26714930867812, Int.negSucc 53075531928739, Int.ofNat 25973374266247, Int.ofNat 6574991947452,
    Int.negSucc 29352715280729, Int.ofNat 16714357224597, Int.ofNat 10495088006868, Int.negSucc 13762991681463, Int.ofNat 11226233127039, Int.ofNat 8237261699730, Int.negSucc 19212961627986, Int.negSucc 9154338641765,
    Int.ofNat 12433741096205, Int.ofNat 10349607181908, Int.negSucc 2403433978400, Int.negSucc 7747295660453, Int.negSucc 2478154459891, Int.ofNat 3574281030577, Int.ofNat 2440958037948, Int.negSucc 780474075948,
    Int.negSucc 1019098777894, Int.negSucc 127945596309, Int.ofNat 186344689225, Int.ofNat 136388295057, Int.ofNat 14737691166, Int.negSucc 32624494597, Int.negSucc 14719462453, Int.negSucc 315183434,
    Int.ofNat 1881629914, Int.ofNat 1184069493, Int.ofNat 277753343, Int.negSucc 55682494, Int.negSucc 33253712, Int.negSucc 20085125, Int.negSucc 3831721, Int.negSucc 942398,
    Int.negSucc 95333, Int.negSucc 11758, Int.negSucc 440, Int.negSucc 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 234165577802755, Int.negSucc 551152498643774, Int.ofNat 807879598593514, Int.negSucc 1207284856036364, Int.ofNat 1723339432630053, Int.negSucc 2273708208986929, Int.ofNat 2763445015180010, Int.negSucc 3044790105093595,
    Int.ofNat 2988812244279653, Int.negSucc 2499719929087713, Int.ofNat 1604978244592528, Int.negSucc 465344215440941, Int.negSucc 647609440388196, Int.ofNat 1440754686387274, Int.negSucc 1711843808861396, Int.ofNat 1376347739945574,
    Int.negSucc 560592313301098, Int.negSucc 402331270362239, Int.ofNat 991335724528927, Int.negSucc 880286589041025, Int.ofNat 228522684386573, Int.ofNat 376646050733646, Int.negSucc 483846287675040, Int.ofNat 188326765062190,
    Int.ofNat 112798883426015, Int.negSucc 168696460069044, Int.ofNat 73916243966155, Int.ofNat 17184024325919, Int.negSucc 46601364235412, Int.ofNat 31940127668977, Int.negSucc 6005351802710, Int.negSucc 22134338296016,
    Int.ofNat 14969566782734, Int.ofNat 2477035646813, Int.negSucc 4198312500412, Int.ofNat 10477494787610, Int.ofNat 2630633102334, Int.negSucc 8691850106978, Int.negSucc 9076735830119, Int.negSucc 2183970890499,
    Int.ofNat 11291466210472, Int.ofNat 9454893342027, Int.negSucc 7095804898207, Int.negSucc 8698760972311, Int.ofNat 1962590978029, Int.ofNat 4360442406248, Int.ofNat 493053626920, Int.negSucc 1142239125695,
    Int.negSucc 680301492765, Int.ofNat 12421832716, Int.ofNat 258361201097, Int.ofNat 93698183672, Int.negSucc 32802135506, Int.negSucc 27916349520, Int.negSucc 7043157630, Int.ofNat 1262027385,
    Int.ofNat 2316590047, Int.ofNat 753442348, Int.ofNat 7920648, Int.negSucc 43350209, Int.negSucc 41164047, Int.negSucc 8741635, Int.negSucc 2423561, Int.negSucc 260232,
    Int.negSucc 34204, Int.negSucc 1312, Int.negSucc 29, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 1245050211200479, Int.ofNat 2488176545171553, Int.negSucc 2473138298608264, Int.ofNat 2423435340064492, Int.negSucc 2302565121032001, Int.ofNat 2068359115375986, Int.negSucc 1682303544974347, Int.ofNat 1125460413258737,
    Int.negSucc 423052683738033, Int.negSucc 347406321291362, Int.ofNat 1045405416116655, Int.negSucc 1511848191557396, Int.ofNat 1604284271717043, Int.negSucc 1280433160912608, Int.ofNat 611919575795356, Int.ofNat 184042648538782,
    Int.negSucc 814633191130304, Int.ofNat 992464990046356, Int.negSucc 643355765300448, Int.ofNat 4558675882111, Int.ofNat 471824836075251, Int.negSucc 494313449557560, Int.ofNat 173169179877727, Int.ofNat 136688671577617,
    Int.negSucc 201318451187785, Int.ofNat 101074606563959, Int.ofNat 10711355292065, Int.negSucc 51234132805138, Int.ofNat 46375785111071, Int.negSucc 27082189703485, Int.negSucc 14742466238332, Int.ofNat 25636811580352,
    Int.negSucc 14858080642716, Int.ofNat 3877533057822, Int.ofNat 17611803273267, Int.negSucc 11245734948824, Int.negSucc 910919430166, Int.ofNat 2236176648651, Int.negSucc 15976527446089, Int.ofNat 2694622918900,
    Int.ofNat 19543437591743, Int.negSucc 317998547409, Int.negSucc 12385009099986, Int.negSucc 2597300820428, Int.ofNat 4258510738669, Int.ofNat 2711101333452, Int.negSucc 255692214981, Int.negSucc 1344759902854,
    Int.negSucc 473495401052, Int.ofNat 319577893023, Int.ofNat 219224570513, Int.ofNat 2891423118, Int.negSucc 37097144905, Int.negSucc 21345749022, Int.negSucc 2454978873, Int.ofNat 3633139392,
    Int.ofNat 1625729925, Int.ofNat 248191295, Int.negSucc 26787812, Int.negSucc 77105134, Int.negSucc 18588845, Int.negSucc 5877459, Int.negSucc 670595, Int.negSucc 93822,
    Int.negSucc 3687, Int.negSucc 84, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 216884820915216, Int.negSucc 395889655467545, Int.ofNat 287728837820968, Int.negSucc 104196817200776, Int.negSucc 144842278717081, Int.ofNat 451189387830556, Int.negSucc 782318411865121, Int.ofNat 1095974085535076,
    Int.negSucc 1325298753856693, Int.ofNat 1401271481954234, Int.negSucc 1266040050718601, Int.ofNat 902167599077223, Int.negSucc 363979643106357, Int.negSucc 232472993747103, Int.ofNat 706038312072614, Int.negSucc 903720093681921,
    Int.ofNat 729602571208972, Int.negSucc 273401615222546, Int.negSucc 240617197480225, Int.ofNat 514011101174256, Int.negSucc 419220051254533, Int.ofNat 97179377210348, Int.ofNat 177780215888089, Int.negSucc 216025978403537,
    Int.ofNat 103593948173066, Int.ofNat 20380199289603, Int.negSucc 67770756865997, Int.ofNat 56558168036341, Int.negSucc 33103902368365, Int.negSucc 15944387322332, Int.ofNat 38988381397405, Int.negSucc 26403969258910,
    Int.ofNat 395815384690, Int.ofNat 27133670530872, Int.negSucc 17258310092360, Int.negSucc 977798068610, Int.ofNat 12415624611094, Int.negSucc 19831368215685, Int.negSucc 8243841077312, Int.ofNat 20226030903677,
    Int.ofNat 8700256626380, Int.negSucc 9212406579488, Int.negSucc 7980014341882, Int.ofNat 462237332863, Int.ofNat 4771665056181, Int.ofNat 1997291090801, Int.negSucc 1646285785594, Int.negSucc 1243036113361,
    Int.ofNat 170157338350, Int.ofNat 339767293466, Int.ofNat 102899679278, Int.negSucc 24052714795, Int.negSucc 44072088544, Int.negSucc 12162044830, Int.ofNat 4144145868, Int.ofNat 2912471265,
    Int.ofNat 861551228, Int.ofNat 73466683, Int.negSucc 129983833, Int.negSucc 36756199, Int.negSucc 13460906, Int.negSucc 1633776, Int.negSucc 243046, Int.negSucc 9783,
    Int.negSucc 229, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 532611896760669, Int.negSucc 1074018355018797, Int.ofNat 1094495500901067, Int.negSucc 1120874680682846, Int.ofNat 1133938631059899, Int.negSucc 1118211123946099, Int.ofNat 1043081880674245, Int.negSucc 894549360705027,
    Int.ofNat 648782990929039, Int.negSucc 324479668083508, Int.negSucc 59462685664318, Int.ofNat 421347655445100, Int.negSucc 694188001281665, Int.ofNat 777108275256730, Int.negSucc 646639758061742, Int.ofNat 317574288716620,
    Int.ofNat 81546567773245, Int.negSucc 388601911671716, Int.ofNat 463646345627552, Int.negSucc 284187454674798, Int.ofNat 3983386307656, Int.ofNat 197197359830744, Int.negSucc 198925071860489, Int.ofNat 82691046560849,
    Int.ofNat 29863030927977, Int.negSucc 71153924073852, Int.ofNat 53841670813677, Int.negSucc 26844569005352, Int.negSucc 14606382041244, Int.ofNat 36963690697263, Int.negSucc 28383269465873, Int.negSucc 2547294477120,
    Int.ofNat 27575521646457, Int.negSucc 12057887654590, Int.negSucc 1055650538886, Int.ofNat 10080977339134, Int.negSucc 15698934746758, Int.negSucc 10506875303852, Int.ofNat 10875752572660, Int.ofNat 12528357949497,
    Int.ofNat 1267405468650, Int.negSucc 10139511286494, Int.negSucc 6759923717222, Int.ofNat 4854366470645, Int.ofNat 5131360461556, Int.negSucc 941156013770, Int.negSucc 1975772709929, Int.negSucc 345706575977,
    Int.ofNat 330892807055, Int.ofNat 281698967172, Int.ofNat 39823911879, Int.negSucc 69880529749, Int.negSucc 30602144562, Int.ofNat 1586586163, Int.ofNat 4254974146, Int.ofNat 2137401725,
    Int.ofNat 372412933, Int.negSucc 190917594, Int.negSucc 67290448, Int.negSucc 29153850, Int.negSucc 3768329, Int.negSucc 595413, Int.negSucc 24539, Int.negSucc 586,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 234642089889759, Int.ofNat 451662047748309, Int.negSucc 412151298951805, Int.ofNat 334532442671642, Int.negSucc 231049792647936, Int.ofNat 87247735959519, Int.ofNat 77912887889188, Int.negSucc 266530173489486,
    Int.ofNat 442742973331333, Int.negSucc 588368992665449, Int.ofNat 654712505684792, Int.negSucc 620858587832043, Int.ofNat 465672838819861, Int.negSucc 215842622898502, Int.negSucc 72355785143043, Int.ofNat 311186467261393,
    Int.negSucc 412771808160831, Int.ofNat 344807613173497, Int.negSucc 141114001050444, Int.negSucc 76051631017285, Int.ofNat 198292829338856, Int.negSucc 172927715945431, Int.ofNat 67665422489014, Int.ofNat 29137227053581,
    Int.negSucc 64256948213596, Int.ofNat 53995544166470, Int.negSucc 31492463281024, Int.negSucc 5464466842692, Int.ofNat 27262610618324, Int.negSucc 33154445312271, Int.ofNat 8701632418737, Int.ofNat 20640323112362,
    Int.negSucc 9909120055636, Int.ofNat 6804222744693, Int.negSucc 853382502471, Int.negSucc 13252917234559, Int.negSucc 806296319270, Int.negSucc 1096711368517, Int.ofNat 6570428290915, Int.ofNat 14167500311038,
    Int.negSucc 5987585474720, Int.negSucc 14441244846668, Int.ofNat 1562189640573, Int.ofNat 7594406748313, Int.ofNat 1179774040369, Int.negSucc 2037638580479, Int.negSucc 1267307857592, Int.ofNat 10561707278,
    Int.ofNat 510086451679, Int.ofNat 184318791000, Int.negSucc 82186194391, Int.negSucc 57728329608, Int.negSucc 7971161794, Int.ofNat 4496786606, Int.ofNat 4409385560, Int.ofNat 1069819402,
    Int.negSucc 224430558, Int.negSucc 113193424, Int.negSucc 59786854, Int.negSucc 8238881, Int.negSucc 1381157, Int.negSucc 58264, Int.negSucc 1421, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 202128965530254, Int.ofNat 409943289434494, Int.negSucc 431142904200108, Int.ofNat 459369536271109, Int.negSucc 494199572389434, Int.ofNat 521637787004564, Int.negSucc 536188983004291, Int.ofNat 519064919569522,
    Int.negSucc 464226813932617, Int.ofNat 357272472209830, Int.negSucc 206617799712650, Int.ofNat 20624427567848, Int.ofNat 162364726244605, Int.negSucc 306914048704431, Int.ofNat 365216114937797, Int.negSucc 319131638801585,
    Int.ofNat 179357639382457, Int.ofNat 2536686135092, Int.negSucc 145506707047728, Int.ofNat 201234081090587, Int.negSucc 147424995053208, Int.ofNat 51576888891324, Int.ofNat 38242474821538, Int.negSucc 74390585416330,
    Int.ofNat 66460119535195, Int.negSucc 44094405940540, Int.negSucc 3865331676835, Int.ofNat 32731426903634, Int.negSucc 45691213048747, Int.ofNat 24376177128437, Int.ofNat 19186109063797, Int.negSucc 21273241412076,
    Int.ofNat 18343718345176, Int.negSucc 5735065721290, Int.negSucc 17699645616303, Int.ofNat 11934276731735, Int.negSucc 7319306922658, Int.negSucc 5703276149110, Int.ofNat 22463555792888, Int.ofNat 3411681797571,
    Int.negSucc 18238292313139, Int.negSucc 4649441956353, Int.ofNat 7313233933370, Int.ofNat 4386719559003, Int.negSucc 699142416191, Int.negSucc 2377262396489, Int.negSucc 784406203104, Int.ofNat 686518551983,
    Int.ofNat 419095712955, Int.negSucc 49798580757, Int.negSucc 86426350453, Int.negSucc 29981983530, Int.ofNat 1161950839, Int.ofNat 7910458381, Int.ofNat 2467795701, Int.negSucc 143780623,
    Int.negSucc 172539960, Int.negSucc 116232238, Int.negSucc 17093966, Int.negSucc 3037057, Int.negSucc 131107, Int.negSucc 3264, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 163409199300600, Int.negSucc 326508916232916, Int.ofNat 307482819283631, Int.negSucc 285713178812256, Int.ofNat 241182634990147, Int.negSucc 189533817764272, Int.ofNat 111710618019329, Int.negSucc 26932293110556,
    Int.negSucc 76721005807778, Int.ofNat 172308784104427, Int.negSucc 258884657161766, Int.ofNat 305815723160864, Int.negSucc 304896615675081, Int.ofNat 244637089452431, Int.negSucc 130751213046881, Int.negSucc 1488431191557,
    Int.ofNat 127075321284856, Int.negSucc 185034694139505, Int.ofNat 180254835222000, Int.negSucc 99949627942519, Int.ofNat 6759371604201, Int.ofNat 67361519197407, Int.negSucc 96746134963362, Int.ofNat 72667992005899,
    Int.negSucc 37316309748603, Int.negSucc 20566433042924, Int.ofNat 52444880218828, Int.negSucc 53385597507323, Int.ofNat 23981667208337, Int.ofNat 27669513362574, Int.negSucc 36373384732083, Int.ofNat 22969208912681,
    Int.ofNat 2162323416690, Int.negSucc 24058247021959, Int.ofNat 15523709388980, Int.negSucc 6470386259190, Int.negSucc 14614470838577, Int.ofNat 22626658628515, Int.ofNat 12382711494956, Int.negSucc 15353309510915,
    Int.negSucc 10921886767035, Int.ofNat 2929378851150, Int.ofNat 7369404023669, Int.ofNat 2427129945012, Int.negSucc 3139465246837, Int.negSucc 2070349512592, Int.ofNat 630518135309, Int.ofNat 704162273079,
    Int.ofNat 71143698431, Int.negSucc 97637306715, Int.negSucc 70306808384, Int.negSucc 9986648669, Int.ofNat 12509624284, Int.ofNat 4960909337, Int.ofNat 221118109, Int.negSucc 231706489,
    Int.negSucc 214467491, Int.negSucc 33691584, Int.negSucc 6337159, Int.negSucc 279894, Int.negSucc 7111, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55511477977491, Int.negSucc 117847400880635, Int.ofNat 128413371168667, Int.negSucc 150896698883763, Int.ofNat 175223900283182, Int.negSucc 205155578416780, Int.ofNat 231443006676458, Int.negSucc 250528696506267,
    Int.ofNat 256341694923723, Int.negSucc 237790433080107, Int.ofNat 198550459769866, Int.negSucc 125852661111744, Int.ofNat 43026024855835, Int.ofNat 55786975372496, Int.negSucc 127362782297138, Int.ofNat 174651072315227,
    Int.negSucc 161823434759988, Int.ofNat 110264173712762, Int.negSucc 27021007225286, Int.negSucc 51534115914807, Int.ofNat 93037973922331, Int.negSucc 97862037223359, Int.ofNat 55293685817009, Int.negSucc 7279125859453,
    Int.negSucc 42940348330562, Int.ofNat 62229511920779, Int.negSucc 45890269297429, Int.ofNat 7200883962474, Int.ofNat 36377644010046, Int.negSucc 38481018138610, Int.ofNat 18476345078262, Int.ofNat 12956798434713,
    Int.negSucc 24705629326773, Int.ofNat 7784093506233, Int.negSucc 4526500180851, Int.negSucc 12673290303584, Int.ofNat 17508240342436, Int.ofNat 14196401511310, Int.negSucc 6856495295955, Int.negSucc 13172324963102,
    Int.negSucc 5033233283172, Int.ofNat 8190420501361, Int.ofNat 6956231305762, Int.negSucc 2808799906376, Int.negSucc 3596991686405, Int.ofNat 117612518239, Int.ofNat 925538220926, Int.ofNat 327243914422,
    Int.negSucc 57264658334, Int.negSucc 132997807867, Int.negSucc 35014379129, Int.ofNat 17362161314, Int.ofNat 8979677678, Int.ofNat 1155819160, Int.negSucc 255842920, Int.negSucc 376011656,
    Int.negSucc 63141357, Int.negSucc 12559484, Int.negSucc 567444, Int.negSucc 14712, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98705686554848, Int.ofNat 198988424814468, Int.negSucc 193197251244395, Int.ofNat 189460137120077, Int.negSucc 175491626727459, Int.ofNat 160774712258810, Int.negSucc 131542033406427, Int.ofNat 99200447037539,
    Int.negSucc 50584973635308, Int.ofNat 1581630763121, Int.ofNat 56773605815664, Int.negSucc 103124671860251, Int.ofNat 140927667978299, Int.negSucc 149293299867000, Int.ofNat 132775714701840, Int.negSucc 85213626645685,
    Int.ofNat 22300819226116, Int.ofNat 40643797330812, Int.negSucc 84528927097054, Int.ofNat 93026749814339, Int.negSucc 71276269403696, Int.ofNat 23075344590339, Int.ofNat 20595903628389, Int.negSucc 54496508966695,
    Int.ofNat 53092652692993, Int.negSucc 30015720139635, Int.negSucc 6484954149448, Int.ofNat 37083291664874, Int.negSucc 27608470592474, Int.ofNat 13116994104895, Int.ofNat 13101838892653, Int.negSucc 19636359269286,
    Int.negSucc 948410753634, Int.negSucc 7284321075309, Int.negSucc 1817635950791, Int.ofNat 13543121057566, Int.ofNat 6326806982925, Int.ofNat 2743583685629, Int.negSucc 8609596063853, Int.negSucc 14051549646125,
    Int.ofNat 5227063791405, Int.ofNat 11646334549453, Int.negSucc 726898158526, Int.negSucc 4828472736847, Int.negSucc 1041857786845, Int.ofNat 896063613286, Int.ofNat 750680304332, Int.ofNat 81960878944,
    Int.negSucc 217451797470, Int.negSucc 81190233391, Int.ofNat 20588769690, Int.ofNat 14878537383, Int.ofNat 3079109318, Int.negSucc 178400714, Int.negSucc 627095093, Int.negSucc 112614517,
    Int.negSucc 23661904, Int.negSucc 1093450, Int.negSucc 28934, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 3590597121491, Int.negSucc 4170801041543, Int.negSucc 2573982458921, Int.ofNat 15291761471523, Int.negSucc 30962113503720, Int.ofNat 51884105895744, Int.negSucc 73003827177081, Int.ofNat 96579687895133,
    Int.negSucc 114093397426593, Int.ofNat 128439911702232, Int.negSucc 127548432894102, Int.ofNat 117880586336405, Int.negSucc 86952145311963, Int.ofNat 49552909900934, Int.ofNat 1796600984233, Int.negSucc 43927437340364,
    Int.ofNat 77964661534779, Int.negSucc 86548522689034, Int.ofNat 70212981775620, Int.negSucc 38942309489119, Int.negSucc 8024119325570, Int.ofNat 34296765096679, Int.negSucc 55475392968914, Int.ofNat 41237939451739,
    Int.negSucc 16718655018298, Int.negSucc 8002446062400, Int.ofNat 34244879184442, Int.negSucc 19941451145280, Int.ofNat 13264328851902, Int.ofNat 3091922998460, Int.negSucc 16212566124721, Int.ofNat 662842538381,
    Int.negSucc 13930620803906, Int.ofNat 7900456617849, Int.ofNat 14968198622664, Int.negSucc 6983093361648, Int.ofNat 8612403263432, Int.ofNat 2064821562025, Int.negSucc 20894117589097, Int.negSucc 1765169090995,
    Int.ofNat 14864113976587, Int.ofNat 3306823112358, Int.negSucc 5094400440282, Int.negSucc 2904875710076, Int.ofNat 397471842653, Int.ofNat 1340412419701, Int.ofNat 371202638651, Int.negSucc 316118750086,
    Int.negSucc 155499277873, Int.ofNat 19178715668, Int.ofNat 22782838215, Int.ofNat 6526750076, Int.ofNat 106232230, Int.negSucc 995977175, Int.negSucc 191295188, Int.negSucc 42408949,
    Int.negSucc 2004316, Int.negSucc 54135, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 57295412017157, Int.negSucc 110185350228504, Int.ofNat 115998068432931, Int.negSucc 111941519558632, Int.ofNat 117440542099757, Int.negSucc 110042722371709, Int.ofNat 110859175337398, Int.negSucc 94657083806763,
    Int.ofNat 85202980890223, Int.negSucc 56121912563508, Int.ofNat 33907816902288, Int.ofNat 4442022063379, Int.negSucc 32416842068322, Int.ofNat 63413844795389, Int.negSucc 79416615888346, Int.ofNat 79984825269659,
    Int.negSucc 69410595644347, Int.ofNat 33886033629821, Int.negSucc 7179937758905, Int.negSucc 34525299008114, Int.ofNat 45703189074773, Int.negSucc 52403783409118, Int.ofNat 35996943641856, Int.negSucc 5019016699258,
    Int.negSucc 10233584667388, Int.ofNat 35994974780233, Int.negSucc 24351518539002, Int.ofNat 15112158096162, Int.negSucc 3026854722042, Int.negSucc 19884507365786, Int.ofNat 12365408215368, Int.negSucc 18510251560107,
    Int.ofNat 7320406049802, Int.ofNat 20707930514958, Int.negSucc 17380978440693, Int.ofNat 8841268148682, Int.ofNat 14516951598683, Int.negSucc 23552060136351, Int.negSucc 11157334073406, Int.ofNat 15441844156775,
    Int.ofNat 8787523246096, Int.negSucc 3890795726290, Int.negSucc 5324606406039, Int.negSucc 737443526467, Int.ofNat 2050737747429, Int.ofNat 849025023009, Int.negSucc 414301735854, Int.negSucc 262445101213,
    Int.ofNat 9330384564, Int.ofNat 32439913395, Int.ofNat 12082517519, Int.ofNat 741050412, Int.negSucc 1508178736, Int.negSucc 309708854, Int.negSucc 72358800, Int.negSucc 3497326,
    Int.negSucc 96429, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22519990064595, Int.ofNat 50438805795299, Int.negSucc 39954461795893, Int.ofNat 39697432244674, Int.negSucc 24163836954378, Int.ofNat 17289621767383, Int.ofNat 2707422943963, Int.negSucc 16146679680397,
    Int.ofNat 37351493084214, Int.negSucc 53983397758088, Int.ofNat 68500825116633, Int.negSucc 80281879401270, Int.ofNat 76966031683716, Int.negSucc 74445094353661, Int.ofNat 47240543834772, Int.negSucc 29031584898186,
    Int.negSucc 10862208692459, Int.ofNat 30535140751432, Int.negSucc 54368935367664, Int.ofNat 55592696081134, Int.negSucc 41876435677758, Int.ofNat 24013901302667, Int.ofNat 12135315796803, Int.negSucc 24342991339402,
    Int.ofNat 41108572315599, Int.negSucc 30018748636263, Int.ofNat 10568177234469, Int.ofNat 4794182774095, Int.negSucc 28312002277470, Int.ofNat 22629741558682, Int.negSucc 16428695343082, Int.negSucc 3714548031571,
    Int.ofNat 26481319486898, Int.negSucc 18394330440696, Int.ofNat 5094583176748, Int.ofNat 23075901410167, Int.negSucc 22380180215027, Int.negSucc 19953801083005, Int.ofNat 13418437149999, Int.ofNat 14552471141983,
    Int.negSucc 1198295421111, Int.negSucc 7949372345935, Int.negSucc 2528803828518, Int.ofNat 2795019311843, Int.ofNat 1521782278953, Int.negSucc 493119829036, Int.negSucc 401694679575, Int.negSucc 12654627758,
    Int.ofNat 43141705406, Int.ofNat 20248938661, Int.ofNat 1889644891, Int.negSucc 2180046448, Int.negSucc 478217403, Int.negSucc 117602471, Int.negSucc 5812834, Int.negSucc 163637,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29858829474472, Int.ofNat 58230005355749, Int.negSucc 62694198648088, Int.ofNat 63263151932020, Int.negSucc 70235698630488, Int.ofNat 70529833765954, Int.negSucc 77840427549324, Int.ofNat 74004174140074,
    Int.negSucc 77636866237469, Int.ofNat 65054882843561, Int.negSucc 60381536053535, Int.ofNat 36594773509086, Int.negSucc 22052868723119, Int.negSucc 8310061484920, Int.ofNat 26549741698136, Int.negSucc 49137939882197,
    Int.ofNat 57520903661754, Int.negSucc 55630240475236, Int.ofNat 44504856724692, Int.negSucc 16981486271817, Int.negSucc 4312960476962, Int.ofNat 33108196944718, Int.negSucc 39621888203723, Int.ofNat 40330917233709,
    Int.negSucc 21652636086554, Int.negSucc 2816231115150, Int.ofNat 20486816698366, Int.negSucc 34750032888960, Int.ofNat 20847735788692, Int.negSucc 8095837763914, Int.negSucc 16687594228841, Int.ofNat 29106185776012,
    Int.negSucc 9929364175917, Int.ofNat 366957738621, Int.ofNat 24013958154027, Int.negSucc 19528668264621, Int.negSucc 25118967489027, Int.ofNat 10125331867302, Int.ofNat 19149176062620, Int.ofNat 2371634545213,
    Int.negSucc 10305292314586, Int.negSucc 4784745222328, Int.ofNat 3466010754021, Int.ofNat 2348278350973, Int.negSucc 535342605861, Int.negSucc 566397328554, Int.negSucc 49029676984, Int.ofNat 53782294069,
    Int.ofNat 31271594871, Int.ofNat 3701244209, Int.negSucc 3011851042, Int.negSucc 704652289, Int.negSucc 182166744, Int.negSucc 9208124, Int.negSucc 264708, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27250708121057, Int.negSucc 57309873959321, Int.ofNat 52101780072680, Int.negSucc 52308365778134, Int.ofNat 44048103843630, Int.negSucc 40686667256833, Int.ofNat 28353410112610, Int.negSucc 20439005933658,
    Int.ofNat 3843067307118, Int.ofNat 8075345022780, Int.negSucc 26451204954152, Int.ofNat 38400263753811, Int.negSucc 52061287762583, Int.ofNat 56413648553579, Int.negSucc 56665657342514, Int.ofNat 46595913406444,
    Int.negSucc 29545012680563, Int.ofNat 8033787208489, Int.ofNat 17182629993362, Int.negSucc 32750533996881, Int.ofNat 46196132279270, Int.negSucc 37152059979874, Int.ofNat 27037805515810, Int.ofNat 3185220600,
    Int.negSucc 19997265071710, Int.ofNat 29159947762314, Int.negSucc 34300547515026, Int.ofNat 7617379809503, Int.ofNat 3103566654401, Int.negSucc 22232126380997, Int.ofNat 28288016799762, Int.ofNat 2195684674070,
    Int.negSucc 3739067438857, Int.ofNat 17588984930884, Int.negSucc 17115791213215, Int.negSucc 24995662607346, Int.ofNat 7465845052533, Int.ofNat 21369010721588, Int.ofNat 5732292272640, Int.negSucc 11934063770200,
    Int.negSucc 7110242528748, Int.ofNat 3965556004380, Int.ofNat 3236621233934, Int.negSucc 532083482089, Int.negSucc 742976370303, Int.negSucc 99196903959, Int.ofNat 63072784525, Int.ofNat 44957264004,
    Int.ofNat 6260909617, Int.negSucc 3982229905, Int.negSucc 991362197, Int.negSucc 269065726, Int.negSucc 13909373, Int.negSucc 408406, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10332174141317, Int.negSucc 24010202929559, Int.ofNat 23340952631879, Int.negSucc 29530056670664, Int.ofNat 30819867481982, Int.negSucc 39346767467456, Int.ofNat 41062092228289, Int.negSucc 50269442349539,
    Int.ofNat 49715944702975, Int.negSucc 56360176316557, Int.ofNat 50008321584848, Int.negSucc 49759949162165, Int.ofNat 35285354706108, Int.negSucc 25159029017910, Int.ofNat 5355652450325, Int.ofNat 12333452430188,
    Int.negSucc 26767347943122, Int.ofNat 42540359130948, Int.negSucc 37877944285361, Int.ofNat 40503522738952, Int.negSucc 15375890034419, Int.ofNat 3352175705456, Int.ofNat 19126374906512, Int.negSucc 33117130619967,
    Int.ofNat 23278083391679, Int.negSucc 25854129742344, Int.negSucc 7060776804581, Int.ofNat 14138750569702, Int.negSucc 17646015100215, Int.ofNat 24890976202737, Int.ofNat 10885620608150, Int.negSucc 7617669349935,
    Int.ofNat 7554096382051, Int.negSucc 15642594615782, Int.negSucc 20013409897914, Int.ofNat 6800069180572, Int.ofNat 20694143844967, Int.ofNat 7747801897844, Int.negSucc 12528875511265, Int.negSucc 9004028298409,
    Int.ofNat 4230880282128, Int.ofNat 4057845050572, Int.negSucc 487268106220, Int.negSucc 912784566553, Int.negSucc 158815086448, Int.ofNat 69867708823, Int.ofNat 60546584652, Int.ofNat 9536442125,
    Int.negSucc 5045879546, Int.negSucc 1332305963, Int.negSucc 379112079, Int.negSucc 20044371, Int.negSucc 601265, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25960847319279, Int.ofNat 42654033667031, Int.negSucc 51284199117528, Int.ofNat 41258208253597, Int.negSucc 48576352776971, Int.ofNat 37167985931375, Int.negSucc 41614692866337, Int.ofNat 28260952819650,
    Int.negSucc 27690444542242, Int.ofNat 12913825556977, Int.negSucc 5622983847236, Int.negSucc 7592799001051, Int.ofNat 21042441597649, Int.negSucc 26620585530149, Int.ofNat 41749400825157, Int.negSucc 32972242358122,
    Int.ofNat 42129991280592, Int.negSucc 18768292834030, Int.ofNat 15962596276535, Int.ofNat 8214490757746, Int.negSucc 21031167997153, Int.ofNat 23106086546733, Int.negSucc 35592278428491, Int.ofNat 8735470112240,
    Int.negSucc 10907954453708, Int.negSucc 13941816529450, Int.ofNat 22698568045975, Int.negSucc 7682331771534, Int.ofNat 18877741021443, Int.ofNat 12562366962884, Int.negSucc 11963702839700, Int.negSucc 1323875327187,
    Int.negSucc 13915704594128, Int.negSucc 12333298191719, Int.ofNat 8157416851179, Int.ofNat 17454008848338, Int.ofNat 7729883989899, Int.negSucc 12014245331468, Int.negSucc 10015370750059, Int.ofNat 4246265793943,
    Int.ofNat 4674531858828, Int.negSucc 417263709089, Int.negSucc 1055369131472, Int.negSucc 219967108678, Int.ofNat 73491944348, Int.ofNat 76703923570, Int.ofNat 13340169503, Int.negSucc 6135804504,
    Int.negSucc 1711089178, Int.negSucc 509748095, Int.negSucc 27567425, Int.negSucc 845021, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 915828208588, Int.negSucc 2754028662975, Int.ofNat 150968920227, Int.ofNat 1852349926071, Int.negSucc 4785740710205, Int.ofNat 10843544820694, Int.negSucc 12401569311468, Int.ofNat 23114080858351,
    Int.negSucc 20976091704773, Int.ofNat 35596513688431, Int.negSucc 27034917542566, Int.ofNat 42589912203234, Int.negSucc 25855920440929, Int.ofNat 37113830347711, Int.negSucc 14344068871589, Int.ofNat 15795942434611,
    Int.ofNat 4145315137408, Int.negSucc 14216965148816, Int.ofNat 17731114429653, Int.negSucc 33760599575672, Int.ofNat 14017597370237, Int.negSucc 24801293152039, Int.negSucc 3395771542844, Int.ofNat 6504938422417,
    Int.negSucc 11767316702637, Int.ofNat 25985850966312, Int.ofNat 704092126433, Int.ofNat 9805838721126, Int.ofNat 8602073869584, Int.negSucc 15961359385403, Int.negSucc 5925149392687, Int.negSucc 10422720334554,
    Int.negSucc 4715041502902, Int.ofNat 10292461545858, Int.ofNat 12643995897426, Int.ofNat 5744630672141, Int.negSucc 10546104403251, Int.negSucc 9898499662147, Int.ofNat 4037051901590, Int.ofNat 4976088555621,
    Int.negSucc 345149356821, Int.negSucc 1152493299427, Int.negSucc 272613426540, Int.ofNat 73933726752, Int.ofNat 91663239154, Int.ofNat 17324679974, Int.negSucc 7170256760, Int.negSucc 2100868082,
    Int.negSucc 654270985, Int.negSucc 36196402, Int.negSucc 1134108, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 18862440597840, Int.negSucc 22242306199463, Int.ofNat 38210586226532, Int.negSucc 22550221882042, Int.ofNat 39106647880885, Int.negSucc 22432671828192, Int.ofNat 38725838068828, Int.negSucc 20520242922623,
    Int.ofNat 34433292426051, Int.negSucc 15249196425400, Int.ofNat 23519338474685, Int.negSucc 5962603500420, Int.ofNat 5261102094890, Int.ofNat 5462828503563, Int.negSucc 16245650650000, Int.ofNat 13809081451522,
    Int.negSucc 30968307484043, Int.ofNat 13003052418656, Int.negSucc 27612150448400, Int.ofNat 2620194098523, Int.negSucc 4956590344917, Int.negSucc 7564056142570, Int.ofNat 19681525061867, Int.negSucc 5736243248610,
    Int.ofNat 21644816307825, Int.ofNat 3910110187937, Int.negSucc 1050899106752, Int.ofNat 3115345625870, Int.negSucc 17428707630059, Int.negSucc 5972275150810, Int.negSucc 4894446262153, Int.ofNat 712796647032,
    Int.ofNat 11517765454227, Int.ofNat 7521554419049, Int.ofNat 2565220630351, Int.negSucc 8445487725929, Int.negSucc 8697940484782, Int.ofNat 3652375872177, Int.ofNat 4908766056847, Int.negSucc 291842183360,
    Int.negSucc 1191785147575, Int.negSucc 307044857378, Int.ofNat 71810837951, Int.ofNat 103522189484, Int.ofNat 21024216974, Int.negSucc 8063169935, Int.negSucc 2466725192, Int.negSucc 801837705,
    Int.negSucc 45386191, Int.negSucc 1453984, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4438546059792, Int.ofNat 18190092584278, Int.negSucc 8134894724812, Int.ofNat 15375300685734, Int.negSucc 5847501817187, Int.ofNat 9441264751781, Int.negSucc 1960441153426, Int.ofNat 205816272136,
    Int.ofNat 3205840568086, Int.negSucc 11541296978318, Int.ofNat 8472705484179, Int.negSucc 23020810725515, Int.ofNat 11621385866289, Int.negSucc 29148545447973, Int.ofNat 10230741901318, Int.negSucc 24387537231955,
    Int.ofNat 3897508994684, Int.negSucc 7525792074052, Int.negSucc 3602766586856, Int.ofNat 13294976872235, Int.negSucc 5912011071338, Int.ofNat 22461931107789, Int.negSucc 1188796465851, Int.ofNat 10645183305536,
    Int.ofNat 3003877851099, Int.negSucc 10130507610796, Int.negSucc 447433503986, Int.negSucc 14746166202791, Int.negSucc 3368119617914, Int.ofNat 1258463146145, Int.ofNat 3157468284559, Int.ofNat 10730439310048,
    Int.ofNat 3174487827130, Int.negSucc 696055203286, Int.negSucc 6101052033080, Int.negSucc 6727684672054, Int.ofNat 3147649371967, Int.ofNat 4489876642066, Int.negSucc 268100379047, Int.negSucc 1169040574793,
    Int.negSucc 316567853582, Int.ofNat 68112257577, Int.ofNat 110622697279, Int.ofNat 23938889898, Int.negSucc 8735931511, Int.negSucc 2770481491, Int.negSucc 938496949, Int.negSucc 54359167,
    Int.negSucc 1781131, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8866836609404, Int.ofNat 6928359336927, Int.negSucc 18618535808146, Int.ofNat 7599129571658, Int.negSucc 20992855293601, Int.ofNat 8650601282260, Int.negSucc 23932641560536, Int.ofNat 9470100554336,
    Int.negSucc 25724632737729, Int.ofNat 9173516727200, Int.negSucc 23984529882872, Int.ofNat 6936606449838, Int.negSucc 16530621727975, Int.ofNat 2712096331593, Int.negSucc 3287160705541, Int.negSucc 2019398788995,
    Int.ofNat 11576883930566, Int.negSucc 4518794187558, Int.ofNat 19807331749159, Int.negSucc 3036509944771, Int.ofNat 14364334021189, Int.ofNat 375648849744, Int.negSucc 1844482052861, Int.ofNat 1108758820631,
    Int.negSucc 13808513015101, Int.negSucc 1177050358238, Int.negSucc 8547584198810, Int.negSucc 532773494432, Int.ofNat 5890672370467, Int.ofNat 3115174222887, Int.ofNat 7974296027259, Int.ofNat 230316929102,
    Int.negSucc 3070864389911, Int.negSucc 3875441627563, Int.negSucc 4455704419800, Int.ofNat 2574889776034, Int.ofNat 3801479504420, Int.negSucc 271133794716, Int.negSucc 1088687643410, Int.negSucc 299459999176,
    Int.ofNat 63821216006, Int.ofNat 111916575172, Int.ofNat 25642175684, Int.negSucc 9128104530, Int.negSucc 2977126353, Int.negSucc 1049219424, Int.negSucc 62200339, Int.negSucc 2085226,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3498381210130, Int.negSucc 19341768502672, Int.ofNat 6819949385705, Int.negSucc 18307391291141, Int.ofNat 6214962906743, Int.negSucc 15827684944229, Int.ofNat 5001460061512, Int.negSucc 11270863170364,
    Int.ofNat 3034061408743, Int.negSucc 4241896863965, Int.ofNat 439804660287, Int.ofNat 4667730773763, Int.negSucc 2150500642744, Int.ofNat 13128576367521, Int.negSucc 3657316724897, Int.ofNat 17162583214385,
    Int.negSucc 3210444658804, Int.ofNat 13166538822622, Int.negSucc 1212860990453, Int.ofNat 1771750300691, Int.ofNat 437114441872, Int.negSucc 9670655168559, Int.ofNat 285111406061, Int.negSucc 11275747402762,
    Int.negSucc 264352465337, Int.negSucc 1516647668736, Int.ofNat 1013773182835, Int.ofNat 7569270988691, Int.ofNat 1778462017352, Int.ofNat 4261335611790, Int.negSucc 1216934574075, Int.negSucc 4085826657036,
    Int.negSucc 2037113530919, Int.negSucc 2346626298906, Int.ofNat 1981610417187, Int.ofNat 2966422538652, Int.negSucc 287230644386, Int.negSucc 962483350429, Int.negSucc 259454980530, Int.ofNat 59581907010,
    Int.ofNat 107208432629, Int.ofNat 25880661627, Int.negSucc 9205210318, Int.negSucc 3061400720, Int.negSucc 1120560820, Int.negSucc 68005312, Int.negSucc 2333467, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1110605324179, Int.ofNat 401080740595, Int.ofNat 2933708547016, Int.negSucc 40346444118, Int.ofNat 4999034832175, Int.negSucc 865521448635, Int.ofNat 8122061925380, Int.negSucc 1915674144123,
    Int.ofNat 11586468992738, Int.negSucc 2881781151925, Int.ofNat 14079400409843, Int.negSucc 3330407684226, Int.ofNat 13830622387502, Int.negSucc 2897179768127, Int.ofNat 9422683729091, Int.negSucc 1630305836098,
    Int.ofNat 1291014797891, Int.negSucc 191004968366, Int.negSucc 7060187236727, Int.ofNat 562296214960, Int.negSucc 10163157995618, Int.ofNat 543968811247, Int.negSucc 5162323992887, Int.ofNat 651355624869,
    Int.ofNat 3446476133146, Int.ofNat 1086514099202, Int.ofNat 6383354204477, Int.ofNat 322708871831, Int.ofNat 887544300431, Int.negSucc 1486625142563, Int.negSucc 3836444076558, Int.negSucc 725657465267,
    Int.negSucc 728365690160, Int.ofNat 1412869240519, Int.ofNat 2115684200522, Int.negSucc 298773600850, Int.negSucc 806941188124, Int.negSucc 204577149557, Int.ofNat 55548456611, Int.ofNat 97200939922,
    Int.ofNat 24634548579, Int.negSucc 8962583582, Int.negSucc 3012836029, Int.negSucc 1143321019, Int.negSucc 71049605, Int.negSucc 2496267, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1451177168996, Int.ofNat 11821768081920, Int.negSucc 2942485183354, Int.ofNat 11842168296560, Int.negSucc 3023229377271, Int.ofNat 11602257725563, Int.negSucc 3031636223513, Int.ofNat 10581707901638,
    Int.negSucc 2809319132020, Int.ofNat 8171526607890, Int.negSucc 2222508949316, Int.ofNat 4026760023037, Int.negSucc 1274180494700, Int.negSucc 1388571769595, Int.negSucc 193045837419, Int.negSucc 6370274747052,
    Int.ofNat 633841635991, Int.negSucc 8332166719337, Int.ofNat 950071069245, Int.negSucc 5528883016538, Int.ofNat 894318314896, Int.ofNat 573091661308, Int.ofNat 758341199564, Int.ofNat 5021591578773,
    Int.ofNat 375005060336, Int.ofNat 3653419491148, Int.negSucc 561882590442, Int.negSucc 1256378586177, Int.negSucc 1088171215384, Int.negSucc 2805352395328, Int.ofNat 49229869329, Int.ofNat 270664227670,
    Int.ofNat 910391419388, Int.ofNat 1358052254259, Int.negSucc 292009870314, Int.negSucc 640184572326, Int.negSucc 144787924987, Int.ofNat 51463028602, Int.ofNat 83328783632, Int.ofNat 22119365124,
    Int.negSucc 8425171538, Int.negSucc 2837870135, Int.negSucc 1114479633, Int.negSucc 70936138, Int.negSucc 2553001, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2011765749082, Int.negSucc 1971065088321, Int.ofNat 3674663581431, Int.negSucc 1824973584604, Int.ofNat 2607624251165, Int.negSucc 1514774102294, Int.ofNat 804848575987, Int.negSucc 1025946629686,
    Int.negSucc 1621518072489, Int.negSucc 385280252682, Int.negSucc 4253306359769, Int.ofNat 303804334834, Int.negSucc 6252069599615, Int.ofNat 865416978472, Int.negSucc 6518927007372, Int.ofNat 1127556107689,
    Int.negSucc 4325589835190, Int.ofNat 1039751540717, Int.negSucc 259619229102, Int.ofNat 705436409433, Int.ofNat 3374775972421, Int.ofNat 242170305766, Int.ofNat 3875747540387, Int.negSucc 317942356015,
    Int.ofNat 964447706038, Int.negSucc 755996055425, Int.negSucc 1990772188935, Int.negSucc 500867576310, Int.negSucc 1569185246829, Int.ofNat 379681819253, Int.ofNat 704670639427, Int.ofNat 506909776406,
    Int.ofNat 760894908654, Int.negSucc 262000646798, Int.negSucc 478917164970, Int.negSucc 89328839205, Int.ofNat 46900454929, Int.ofNat 67433858442, Int.ofNat 18729148439, Int.negSucc 7643697249,
    Int.negSucc 2558455568, Int.negSucc 1037849639, Int.negSucc 67679711, Int.negSucc 2496267, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68393619051, Int.negSucc 3968635371526, Int.ofNat 198514841651, Int.negSucc 4274402247899, Int.ofNat 374008839913, Int.negSucc 4768561214375, Int.ofNat 630693619192, Int.negSucc 5201916820331,
    Int.ofNat 906585782493, Int.negSucc 5199907787263, Int.ofNat 1111922408268, Int.negSucc 4354308384172, Int.ofNat 1151944440347, Int.negSucc 2456735688828, Int.ofNat 971822617978, Int.ofNat 169856370666,
    Int.ofNat 597317429812, Int.ofNat 2496765803891, Int.ofNat 129040381221, Int.ofNat 3189211172161, Int.negSucc 307946705499, Int.ofNat 1711207815351, Int.negSucc 579334821677, Int.negSucc 691627063839,
    Int.negSucc 509137167879, Int.negSucc 1708806022144, Int.negSucc 35451461796, Int.negSucc 556584109090, Int.ofNat 412521688622, Int.ofNat 739267345664, Int.ofNat 218929999948, Int.ofNat 345634045875,
    Int.negSucc 213047826950, Int.negSucc 336072531371, Int.negSucc 44668664025, Int.ofNat 41547629736, Int.ofNat 51379910578, Int.ofNat 14940771257, Int.negSucc 6687863736, Int.negSucc 2207572470,
    Int.negSucc 923255233, Int.negSucc 61703857, Int.negSucc 2333467, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 1801492299313, Int.ofNat 1083207082368, Int.negSucc 3517682642888, Int.ofNat 1093910978073, Int.negSucc 3229777387746, Int.ofNat 1095237642123, Int.negSucc 2658120069807, Int.ofNat 1051438757565,
    Int.negSucc 1721620417944, Int.ofNat 922341376871, Int.negSucc 427979938695, Int.ofNat 682755628111, Int.ofNat 1018143660356, Int.ofNat 344778526719, Int.ofNat 2164253085127, Int.negSucc 30980095613,
    Int.ofNat 2444712326055, Int.negSucc 348511633005, Int.ofNat 1572144612763, Int.negSucc 508847047373, Int.negSucc 12515796780, Int.negSucc 442751039613, Int.negSucc 1174810255702, Int.negSucc 154245677028,
    Int.negSucc 1007118668750, Int.ofNat 196310202592, Int.ofNat 51544120371, Int.ofNat 298379561969, Int.ofNat 566750157328, Int.ofNat 43031520510, Int.ofNat 95999164876, Int.negSucc 155313060376,
    Int.negSucc 219505993511, Int.negSucc 13613542766, Int.ofNat 35388660353, Int.ofNat 36713943775, Int.ofNat 11210180117, Int.negSucc 5637450677, Int.negSucc 1822901694, Int.negSucc 784476892,
    Int.negSucc 53750976, Int.negSucc 2085226, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 322449104035, Int.negSucc 3641947866, Int.ofNat 620468354160, Int.ofNat 200073663427, Int.ofNat 544833998957, Int.ofNat 585168726368, Int.ofNat 413578395438, Int.ofNat 1089201000009,
    Int.ofNat 227518611338, Int.ofNat 1585122613056, Int.ofNat 2383072485, Int.ofNat 1875928488840, Int.negSucc 224313318154, Int.ofNat 1746499530983, Int.negSucc 396281600058, Int.ofNat 1096076850629,
    Int.negSucc 455560444173, Int.ofNat 102878260762, Int.negSucc 369609480846, Int.negSucc 741229900336, Int.negSucc 158127437950, Int.negSucc 910360450287, Int.ofNat 89693807318, Int.negSucc 357672445635,
    Int.ofNat 228554457717, Int.ofNat 285448485707, Int.ofNat 153140175430, Int.ofNat 342385816711, Int.negSucc 41373969562, Int.negSucc 26565676597, Int.negSucc 99932400625, Int.negSucc 131844175350,
    Int.ofNat 4377256763, Int.ofNat 28730653502, Int.ofNat 24454165106, Int.ofNat 7890243906, Int.negSucc 4572420670, Int.negSucc 1440314955, Int.negSucc 636552971, Int.negSucc 44731897,
    Int.negSucc 1781131, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 695716948294, Int.negSucc 94087117176, Int.ofNat 1404795676021, Int.negSucc 130621856085, Int.ofNat 1428674042562, Int.negSucc 197469545192, Int.ofNat 1416172838584, Int.negSucc 280751286692,
    Int.ofNat 1298509723171, Int.negSucc 357763958770, Int.ofNat 1009535756834, Int.negSucc 399027642772, Int.ofNat 531370447337, Int.negSucc 376246780090, Int.negSucc 52056215930, Int.negSucc 276024434383,
    Int.negSucc 538904284381, Int.negSucc 114220228604, Int.negSucc 692603999072, Int.ofNat 58176282820, Int.negSucc 429835820969, Int.ofNat 167542116219, Int.ofNat 28622582307, Int.ofNat 156344796366,
    Int.ofNat 281530243543, Int.ofNat 41513173715, Int.ofNat 156957346254, Int.negSucc 63961605042, Int.negSucc 66816063559, Int.negSucc 55039533033, Int.negSucc 71342442527, Int.ofNat 12060013276,
    Int.ofNat 22088259348, Int.ofNat 15034610201, Int.ofNat 5188519093, Int.negSucc 3563466391, Int.negSucc 1088696475, Int.negSucc 493160685, Int.negSucc 35556649, Int.negSucc 1453984,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 171707376565, Int.ofNat 682470014913, Int.negSucc 344471135881, Int.ofNat 620389045519, Int.negSucc 344784712157, Int.ofNat 490309839325, Int.negSucc 336351126585, Int.ofNat 288292683865,
    Int.negSucc 308037635996, Int.ofNat 26985932242, Int.negSucc 249709207690, Int.negSucc 248457107101, Int.negSucc 158437270165, Int.negSucc 456262651290, Int.negSucc 44897229420, Int.negSucc 503854544500,
    Int.ofNat 64211302584, Int.negSucc 349827214790, Int.ofNat 132640817095, Int.negSucc 68657696728, Int.ofNat 132162141524, Int.ofNat 159193933879, Int.ofNat 66168283433, Int.ofNat 182328469762,
    Int.negSucc 17869790022, Int.ofNat 41321382126, Int.negSucc 54050813085, Int.negSucc 63759048135, Int.negSucc 24045106046, Int.negSucc 33379106447, Int.ofNat 13032837502, Int.ofNat 16003052620,
    Int.ofNat 8386011033, Int.ofNat 3167495911, Int.negSucc 2664563249, Int.negSucc 787034821, Int.negSucc 364689475, Int.negSucc 26989252, Int.negSucc 1134108, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 60413443996, Int.negSucc 180403790802, Int.negSucc 139471141464, Int.negSucc 166359240141, Int.negSucc 191621118401, Int.negSucc 137413167190, Int.negSucc 264847208975, Int.negSucc 93155991200,
    Int.negSucc 336130531517, Int.negSucc 35921286685, Int.negSucc 372867819184, Int.ofNat 26816188250, Int.negSucc 341974436188, Int.ofNat 81605834379, Int.negSucc 229432265658, Int.ofNat 111779514759,
    Int.negSucc 62561829377, Int.ofNat 104782231342, Int.ofNat 86714814041, Int.ofNat 61959321179, Int.ofNat 140235130961, Int.ofNat 4310643474, Int.ofNat 81890251331, Int.negSucc 34851963342,
    Int.negSucc 12008761506, Int.negSucc 33779129360, Int.negSucc 44791916487, Int.negSucc 6135270375, Int.negSucc 12111409353, Int.ofNat 10610465611, Int.ofNat 10883987368, Int.ofNat 4098895483,
    Int.ofNat 1776576969, Int.negSucc 1908812060, Int.negSucc 543968763, Int.negSucc 257334140, Int.negSucc 19556859, Int.negSucc 845021, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7662686830, Int.negSucc 272177883004, Int.ofNat 19952039252, Int.negSucc 270416100907, Int.ofNat 33055837978, Int.negSucc 261607243043, Int.ofNat 52131013384, Int.negSucc 236779978094,
    Int.ofNat 72615338464, Int.negSucc 187151721068, Int.ofNat 87987788773, Int.negSucc 110578558579, Int.ofNat 91038782971, Int.negSucc 18597029198, Int.ofNat 76736705993, Int.ofNat 61645487898,
    Int.ofNat 46025751611, Int.ofNat 97825491546, Int.ofNat 8258763115, Int.ofNat 75593107976, Int.negSucc 21048729807, Int.ofNat 18045810199, Int.negSucc 28867175006, Int.negSucc 25542220668,
    Int.negSucc 15726375834, Int.negSucc 25248649485, Int.ofNat 1971642469, Int.negSucc 1868633541, Int.ofNat 7197421593, Int.ofNat 6924453658, Int.ofNat 1606232160, Int.ofNat 898555100,
    Int.negSucc 1308129565, Int.negSucc 359313277, Int.negSucc 173199124, Int.negSucc 13523656, Int.negSucc 601265, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 51852580633, Int.ofNat 73227121935, Int.negSucc 98190158143, Int.ofNat 73764675413, Int.negSucc 81479657239, Int.ofNat 73609685718, Int.negSucc 53697968491, Int.ofNat 70588685709,
    Int.negSucc 16921529764, Int.ofNat 62273105031, Int.ofNat 22891383965, Int.ofNat 47148205138, Int.ofNat 55322388935, Int.ofNat 26043176918, Int.ofNat 68359057682, Int.ofNat 3079529937,
    Int.ofNat 55427393017, Int.negSucc 15006272895, Int.ofNat 23068138515, Int.negSucc 21926665366, Int.negSucc 8935829853, Int.negSucc 16340513886, Int.negSucc 20849136342, Int.negSucc 4339816368,
    Int.negSucc 11211868317, Int.ofNat 4140985627, Int.ofNat 1968615234, Int.ofNat 4155720086, Int.ofNat 4105321723, Int.ofNat 335905626, Int.ofNat 394306090, Int.negSucc 856396145,
    Int.negSucc 226719219, Int.negSucc 111141917, Int.negSucc 8920727, Int.negSucc 408406, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23977621382, Int.ofNat 2808685733, Int.ofNat 46209945466, Int.ofNat 9375276479, Int.ofNat 40931048839, Int.ofNat 21090788050, Int.ofNat 32140939131, Int.ofNat 34903151824,
    Int.ofNat 20322942861, Int.ofNat 46134476634, Int.ofNat 6869124575, Int.ofNat 49432068021, Int.negSucc 5750836247, Int.ofNat 41139268596, Int.negSucc 14467053628, Int.ofNat 22423813780,
    Int.negSucc 16859696742, Int.ofNat 743845541, Int.negSucc 12728052649, Int.negSucc 13349149036, Int.negSucc 4885160216, Int.negSucc 13908008379, Int.ofNat 1964598844, Int.negSucc 5371018633,
    Int.ofNat 4258335562, Int.ofNat 1665647421, Int.ofNat 2379457994, Int.ofNat 2105214188, Int.negSucc 40862004, Int.ofNat 156744275, Int.negSucc 514921415, Int.negSucc 134767677,
    Int.negSucc 67867357, Int.negSucc 5610693, Int.negSucc 264708, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r2_e0_M : List (List Int) := c2_LHB_2_r2_e0_p0 ++ c2_LHB_2_r2_e0_p1 ++ c2_LHB_2_r2_e0_p2 ++ c2_LHB_2_r2_e0_p3 ++ c2_LHB_2_r2_e0_p4 ++ c2_LHB_2_r2_e0_p5 ++ c2_LHB_2_r2_e0_p6
private def c2_LHB_2_r2_e0 : List (List Int) × Nat := (c2_LHB_2_r2_e0_M, 1982206834291639)
private def c2_LHB_2_r2 : List (List (List Int) × Nat) := [c2_LHB_2_r2_e0]

private def c2_LHB_2_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 15402777184971230424, Int.ofNat 28962241761493847617, Int.negSucc 23572971969336319680, Int.ofNat 15491819997623477802, Int.negSucc 6775424129206693566, Int.ofNat 23493053586131507, Int.ofNat 3176164634876992342, Int.negSucc 3172022574964110249,
    Int.ofNat 1647941902937691059, Int.negSucc 223313148196563619, Int.negSucc 425828273476936343, Int.ofNat 452681791735597968, Int.negSucc 258617510366037092, Int.ofNat 96070075989604075, Int.negSucc 20637619870277149, Int.ofNat 118488855703848,
    Int.ofNat 1189308878003885, Int.ofNat 83649940255975, Int.negSucc 254575596342434, Int.negSucc 30206146628430, Int.ofNat 101362386670868, Int.negSucc 8109728702817, Int.negSucc 35113623504554, Int.ofNat 8439708404346,
    Int.ofNat 11789951226205, Int.negSucc 6263619354947, Int.negSucc 7972950911481, Int.ofNat 5715418302640, Int.ofNat 1780813920910, Int.negSucc 4390912054369, Int.ofNat 3660795468569, Int.ofNat 1945424463023,
    Int.negSucc 1051513244632, Int.ofNat 2036920623958, Int.negSucc 2131151276190, Int.negSucc 3175435481621, Int.ofNat 1076337640022, Int.negSucc 1077236633056, Int.negSucc 505237031198, Int.ofNat 5816616196911,
    Int.ofNat 2891103876300, Int.negSucc 6138139635640, Int.negSucc 5124239433567, Int.ofNat 3019408554265, Int.ofNat 4740467335241, Int.negSucc 75203188473, Int.negSucc 2652412206213, Int.negSucc 980360044881,
    Int.ofNat 796010322351, Int.ofNat 727944689699, Int.ofNat 26163733505, Int.negSucc 248520024142, Int.negSucc 129430524665, Int.ofNat 19182906134, Int.ofNat 45174505079, Int.ofNat 16594740505,
    Int.negSucc 2100868476, Int.negSucc 5515598358, Int.negSucc 2304758674, Int.negSucc 102985383, Int.ofNat 340918033, Int.ofNat 244212035, Int.ofNat 61693636, Int.ofNat 4898201,
    Int.negSucc 9262906, Int.negSucc 5277595, Int.negSucc 2245079, Int.negSucc 671444, Int.negSucc 177336, Int.negSucc 37966, Int.negSucc 7343, Int.negSucc 1200,
    Int.negSucc 178, Int.negSucc 23, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 25299157525220507583, Int.negSucc 47052357866732100460, Int.ofNat 36952514080800062773, Int.negSucc 22434548981555841168, Int.ofNat 7583743337175797212, Int.ofNat 3074074958288875113, Int.negSucc 7232650969705312343, Int.ofNat 6049195259326508879,
    Int.negSucc 2747118673953403172, Int.ofNat 95623828374962461, Int.ofNat 957864516705069681, Int.negSucc 884529026800042474, Int.ofNat 472850052014682321, Int.negSucc 164371047459362014, Int.ofNat 30751014863631289, Int.ofNat 2054087375400683,
    Int.negSucc 2410429977639896, Int.negSucc 285609684588382, Int.ofNat 503020107494215, Int.ofNat 86566104464722, Int.negSucc 190958833405731, Int.negSucc 2907984215003, Int.ofNat 79057304194851, Int.negSucc 19063756407572,
    Int.negSucc 31283254344376, Int.ofNat 16375953005458, Int.ofNat 2990535558917, Int.negSucc 7413651380043, Int.negSucc 1891853424812, Int.ofNat 2303892568365, Int.ofNat 7765380296024, Int.negSucc 2039006007540,
    Int.negSucc 873964264947, Int.ofNat 7064797926782, Int.negSucc 5961859699844, Int.negSucc 7824018661367, Int.ofNat 3871032888685, Int.negSucc 1691190747714, Int.negSucc 2348070937112, Int.ofNat 11952326154865,
    Int.ofNat 6470132346336, Int.negSucc 12951497261478, Int.negSucc 10364818464371, Int.ofNat 6608811743794, Int.ofNat 9328222202516, Int.negSucc 413238679732, Int.negSucc 5149462337373, Int.negSucc 1933323081664,
    Int.ofNat 1537326690134, Int.ofNat 1499350545213, Int.ofNat 38888763228, Int.negSucc 516861422280, Int.negSucc 241590842459, Int.ofNat 35712958073, Int.ofNat 88583665964, Int.ofNat 35484844058,
    Int.negSucc 6024872283, Int.negSucc 10505074044, Int.negSucc 4556027715, Int.negSucc 319571753, Int.ofNat 792724942, Int.ofNat 428435296, Int.ofNat 146061048, Int.ofNat 359019,
    Int.negSucc 15817420, Int.negSucc 11273481, Int.negSucc 4264425, Int.negSucc 1369833, Int.negSucc 341593, Int.negSucc 76232, Int.negSucc 14178, Int.negSucc 2388,
    Int.negSucc 344, Int.negSucc 45, Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 9429799481024411026, Int.ofNat 16167716782493508112, Int.negSucc 9057713289626010253, Int.ofNat 206094272744361154, Int.ofNat 6937627183527644155, Int.negSucc 9860207121213655170, Int.ofNat 8409207912949943193, Int.negSucc 4625829427730731797,
    Int.ofNat 1070313591445608858, Int.ofNat 837541118512006151, Int.negSucc 1182886105975305992, Int.ofNat 786777178416416554, Int.negSucc 337773404884295125, Int.ofNat 87512624648929538, Int.negSucc 3792850887888166, Int.negSucc 7094805433865933,
    Int.ofNat 2090510487940122, Int.ofNat 679927475744943, Int.negSucc 455147650914033, Int.negSucc 170929864195097, Int.ofNat 191567722681203, Int.ofNat 22494080477794, Int.negSucc 73200447854537, Int.ofNat 3206013915650,
    Int.ofNat 27758488883438, Int.negSucc 8204303346616, Int.negSucc 18697335826277, Int.ofNat 10346677063345, Int.ofNat 4977618863636, Int.negSucc 8245461889898, Int.ofNat 6609641930920, Int.ofNat 3637491774578,
    Int.negSucc 1539757253428, Int.ofNat 3830916556806, Int.negSucc 4831506110179, Int.negSucc 5972276467681, Int.ofNat 2376821339217, Int.negSucc 2405150517711, Int.negSucc 655228584890, Int.ofNat 11911276618230,
    Int.ofNat 5134754373411, Int.negSucc 12706504027419, Int.negSucc 9753109304499, Int.ofNat 6495948917744, Int.ofNat 9302414730446, Int.negSucc 465286599098, Int.negSucc 5331560392666, Int.negSucc 1822917260021,
    Int.ofNat 1663869348548, Int.ofNat 1426150957436, Int.ofNat 10737576865, Int.negSucc 501937512893, Int.negSucc 247904455096, Int.ofNat 44236358633, Int.ofNat 90436419478, Int.ofNat 31468275022,
    Int.negSucc 5054579069, Int.negSucc 10972504268, Int.negSucc 4444934958, Int.negSucc 114341072, Int.ofNat 695196387, Int.ofNat 476376873, Int.ofNat 117298162, Int.ofNat 6909993,
    Int.negSucc 18571335, Int.negSucc 10415647, Int.negSucc 4329628, Int.negSucc 1287512, Int.negSucc 335258, Int.negSucc 71370, Int.negSucc 13627, Int.negSucc 2213,
    Int.negSucc 324, Int.negSucc 41, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 11737410997163289851, Int.ofNat 24110065891030522061, Int.negSucc 25078150332870286771, Int.ofNat 24338337214100407690, Int.negSucc 20454458150233746319, Int.ofNat 13864216624328172722, Int.negSucc 6672340766159809164, Int.ofNat 1185739113627162605,
    Int.ofNat 1527215495317396820, Int.negSucc 1939610152337142545, Int.ofNat 1273864893697826107, Int.negSucc 535457339629532854, Int.ofNat 118572297725031509, Int.ofNat 17328915408548971, Int.negSucc 27004394721062443, Int.ofNat 10562542795839970,
    Int.negSucc 664560289020207, Int.negSucc 1247471069030931, Int.ofNat 307207009066708, Int.ofNat 299196629128523, Int.negSucc 150788191044262, Int.negSucc 79445546460681, Int.ofNat 79400314145444, Int.ofNat 7778203451293,
    Int.negSucc 36888130433186, Int.ofNat 6478318677014, Int.ofNat 7882467301843, Int.negSucc 3698941317006, Int.negSucc 5299859334476, Int.ofNat 1936360322004, Int.ofNat 9665624668692, Int.negSucc 2574300390040,
    Int.negSucc 1419099927451, Int.ofNat 7008472721826, Int.negSucc 6257643761854, Int.negSucc 7584756518407, Int.ofNat 3944147325344, Int.negSucc 1686355381854, Int.negSucc 1573072167044, Int.ofNat 12119665234942,
    Int.ofNat 5271252177102, Int.negSucc 13610628384211, Int.negSucc 9488584245210, Int.ofNat 7481135099810, Int.ofNat 9032112448222, Int.negSucc 1073956799120, Int.negSucc 5211267487192, Int.negSucc 1624609119414,
    Int.ofNat 1668544749880, Int.ofNat 1427876817888, Int.negSucc 35206654845, Int.negSucc 527178194846, Int.negSucc 221037405644, Int.ofNat 48993781967, Int.ofNat 87786918667, Int.ofNat 31997450126,
    Int.negSucc 7445643343, Int.negSucc 10531679959, Int.negSucc 4158980975, Int.negSucc 149838835, Int.ofNat 808900518, Int.ofNat 412061268, Int.ofNat 129434019, Int.negSucc 3224545,
    Int.negSucc 16584037, Int.negSucc 10755715, Int.negSucc 4010040, Int.negSucc 1246356, Int.negSucc 307355, Int.negSucc 66811, Int.negSucc 12273, Int.negSucc 2013,
    Int.negSucc 285, Int.negSucc 36, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 26785299724908676527, Int.negSucc 51606134657021130877, Int.ofNat 45448682515309537069, Int.negSucc 35070088855011948967, Int.ofNat 21985132732675448637, Int.negSucc 9330338734109343247, Int.ofNat 268975651184253832, Int.ofNat 3874673964312112991,
    Int.negSucc 4083773892527001466, Int.ofNat 2509819309901978080, Int.negSucc 942301751894577500, Int.ofNat 94427520082255341, Int.ofNat 142494388270759044, Int.negSucc 113289354818055974, Int.ofNat 45271635801546175, Int.negSucc 8187080914038738,
    Int.negSucc 2121941860046611, Int.ofNat 1720695392745933, Int.ofNat 37099528218906, Int.negSucc 445942779745668, Int.ofNat 85339842435540, Int.ofNat 130269064162666, Int.negSucc 58561324483050, Int.negSucc 39470504272629,
    Int.ofNat 32671287623941, Int.ofNat 6998393631043, Int.negSucc 24441500629438, Int.ofNat 5555879894554, Int.ofNat 8526662901971, Int.negSucc 5757448295951, Int.ofNat 4504074585463, Int.ofNat 2479615267759,
    Int.ofNat 209269572502, Int.ofNat 3201001634661, Int.negSucc 6540901753623, Int.negSucc 4839667416406, Int.ofNat 3058171638562, Int.negSucc 3088389340157, Int.ofNat 399786055649, Int.ofNat 12594380623663,
    Int.ofNat 3145160664588, Int.negSucc 13850475572178, Int.negSucc 8163402883630, Int.ofNat 7789632789837, Int.ofNat 8662578959455, Int.negSucc 1395846143372, Int.negSucc 5347151763326, Int.negSucc 1397276356538,
    Int.ofNat 1854714038108, Int.ofNat 1324805554341, Int.negSucc 110133175486, Int.negSucc 511267113566, Int.negSucc 213633626935, Int.ofNat 60646821000, Int.ofNat 89737733239, Int.ofNat 26293464471,
    Int.negSucc 7429474073, Int.negSucc 10704559869, Int.negSucc 3938782945, Int.ofNat 139852405, Int.ofNat 726326116, Int.ofNat 438721979, Int.ofNat 99560511, Int.negSucc 934087,
    Int.negSucc 18546128, Int.negSucc 9940526, Int.negSucc 3869383, Int.negSucc 1130315, Int.negSucc 282227, Int.negSucc 59023, Int.negSucc 10841, Int.negSucc 1724,
    Int.negSucc 242, Int.negSucc 30, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 25809974684038052600, Int.ofNat 48067675980918666992, Int.negSucc 38016160309712993688, Int.ofNat 23591065492557597392, Int.negSucc 8564336343139411136, Int.negSucc 2868961890637759144, Int.ofNat 8245909574056757023, Int.negSucc 8081140734930234258,
    Int.ofNat 5046931503792596537, Int.negSucc 1922926177069005763, Int.ofNat 106415207248758184, Int.ofNat 439928274057455043, Int.negSucc 356113150798805404, Int.ofNat 158341114318745851, Int.negSucc 39498979675163344, Int.negSucc 631063020245854,
    Int.ofNat 5167820421727874, Int.negSucc 1538901248531838, Int.negSucc 615032140407293, Int.ofNat 538694343145474, Int.ofNat 61628432619564, Int.negSucc 199559997965246, Int.ofNat 34113447939750, Int.ofNat 60175859525560,
    Int.negSucc 32228232508280, Int.negSucc 16565288132520, Int.ofNat 12566359463832, Int.ofNat 6220602680836, Int.negSucc 10466619004043, Int.negSucc 213100636639, Int.ofNat 12843325227299, Int.negSucc 2824277891514,
    Int.negSucc 2456486814061, Int.ofNat 6322389331867, Int.negSucc 6589124698874, Int.negSucc 6763109880102, Int.ofNat 3833719044175, Int.negSucc 1660585935066, Int.ofNat 162068220118, Int.ofNat 12139523325226,
    Int.ofNat 2668724180486, Int.negSucc 14565741975690, Int.negSucc 7497717599933, Int.ofNat 9005388497538, Int.ofNat 8239275981397, Int.negSucc 2333073110063, Int.negSucc 5219772979715, Int.negSucc 991336119040,
    Int.ofNat 1888437173423, Int.ofNat 1259186733688, Int.negSucc 176145369794, Int.negSucc 535283177680, Int.negSucc 178156048680, Int.ofNat 72857007326, Int.ofNat 84675244788, Int.ofNat 24875875939,
    Int.negSucc 9893040873, Int.negSucc 10378101896, Int.negSucc 3372275338, Int.ofNat 159718674, Int.ofNat 821406590, Int.ofNat 376064342, Int.ofNat 98319220, Int.negSucc 9389501,
    Int.negSucc 17548220, Int.negSucc 9714965, Int.negSucc 3514682, Int.negSucc 1025327, Int.negSucc 246923, Int.negSucc 50939, Int.negSucc 9116, Int.negSucc 1417,
    Int.negSucc 195, Int.negSucc 24, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 10755280474315030318, Int.negSucc 18306761200254054691, Int.ofNat 9760929730082808053, Int.ofNat 1117281017043938003, Int.negSucc 10290217558534967061, Int.ofNat 14545440632597273527, Int.negSucc 13258947184114059349, Int.ofNat 8534108519623977167,
    Int.negSucc 3496649478010080405, Int.ofNat 246615183815423717, Int.ofNat 918243068284450083, Int.negSucc 837392796131039092, Int.ofNat 424457038200163533, Int.negSucc 130607956087159488, Int.ofNat 12157203446940038, Int.ofNat 11394529408485016,
    Int.negSucc 6437053848879810, Int.ofNat 352126089422460, Int.ofNat 1290764179503411, Int.negSucc 464141315825196, Int.negSucc 262121306975253, Int.ofNat 221964781913200, Int.ofNat 34416288978958, Int.negSucc 97274779754167,
    Int.ofNat 14634715022474, Int.ofNat 33939167923478, Int.negSucc 24033554188708, Int.negSucc 5818974481548, Int.ofNat 11102629554525, Int.ofNat 798629919193, Int.ofNat 1627844932252, Int.negSucc 647287465833,
    Int.ofNat 3029286535394, Int.ofNat 2522044379552, Int.negSucc 9228097358514, Int.negSucc 3051763122287, Int.ofNat 4164960416926, Int.negSucc 3925106400271, Int.ofNat 2081723706730, Int.ofNat 13171344574123,
    Int.negSucc 241465348621, Int.negSucc 15210589817948, Int.negSucc 5241243149731, Int.ofNat 9635144671581, Int.ofNat 7282978916161, Int.negSucc 2865251742096, Int.negSucc 5163730372834, Int.negSucc 663424711738,
    Int.ofNat 2086267090585, Int.ofNat 1120392844661, Int.negSucc 294695209977, Int.negSucc 509486943039, Int.negSucc 153349927865, Int.ofNat 83710045477, Int.ofNat 85609650489, Int.ofNat 17798468913,
    Int.negSucc 10741325473, Int.negSucc 9988020974, Int.negSucc 3074451335, Int.ofNat 493979958, Int.ofNat 750398090, Int.ofNat 372771019, Int.ofNat 72099645, Int.negSucc 11428251,
    Int.negSucc 18034634, Int.negSucc 9008485, Int.negSucc 3174310, Int.negSucc 898091, Int.negSucc 209421, Int.negSucc 42417, Int.negSucc 7299, Int.negSucc 1118,
    Int.negSucc 147, Int.negSucc 17, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 5772010580056597063, Int.negSucc 13063959772226731222, Int.ofNat 16702519259334570561, Int.negSucc 20113216097508321443, Int.ofNat 20750265892093985193, Int.negSucc 17452765999398170595, Int.ofNat 11285825714691241042, Int.negSucc 4806265052860496909,
    Int.ofNat 287357699373805454, Int.ofNat 1578298242116033044, Int.negSucc 1567793418442209044, Int.ofNat 889328986381634913, Int.negSucc 319647030615516522, Int.ofNat 51071857220311193, Int.ofNat 19196073330410272, Int.negSucc 16978846721647882,
    Int.ofNat 4424921401399709, Int.ofNat 1651039581270568, Int.negSucc 1724446206693151, Int.ofNat 127232031159570, Int.ofNat 501575848016652, Int.negSucc 197650799860530, Int.negSucc 113215688327183, Int.ofNat 100421972420683,
    Int.ofNat 11288883556152, Int.negSucc 47166043088549, Int.ofNat 4959819423803, Int.ofNat 23292544921055, Int.negSucc 12307285030337, Int.negSucc 5841031108009, Int.ofNat 15034017190020, Int.negSucc 1355089898032,
    Int.negSucc 3439879032852, Int.ofNat 3900369653745, Int.negSucc 6588948192829, Int.negSucc 4681220477070, Int.ofNat 3124060622319, Int.negSucc 1614929963265, Int.ofNat 3082119881194, Int.ofNat 11402669642818,
    Int.negSucc 1582014855006, Int.negSucc 15051096308686, Int.negSucc 4034052016699, Int.ofNat 10662609843390, Int.ofNat 6599407358188, Int.negSucc 3996182197281, Int.negSucc 4951460953326, Int.negSucc 40446851999,
    Int.ofNat 2104567752315, Int.ofNat 954924621392, Int.negSucc 363324098492, Int.negSucc 517820715673, Int.negSucc 111806292757, Int.ofNat 101190805912, Int.ofNat 76705076400, Int.ofNat 14230326508,
    Int.negSucc 12572641982, Int.negSucc 9695497263, Int.negSucc 2244791624, Int.ofNat 543704234, Int.ofNat 797616618, Int.ofNat 316762211, Int.ofNat 57534759, Int.negSucc 16266920,
    Int.negSucc 17815394, Int.negSucc 8183061, Int.negSucc 2822917, Int.negSucc 752697, Int.negSucc 174327, Int.negSucc 33254, Int.negSucc 5698, Int.negSucc 816,
    Int.negSucc 107, Int.negSucc 12, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_2_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 12722077585605691917, Int.ofNat 25344703253926092086, Int.negSucc 24594669596846135341, Int.ofNat 22196974813438670665, Int.negSucc 17498720078106392289, Int.ofNat 11017410831934202049, Int.negSucc 4446305490176058756, Int.negSucc 337375104162844462,
    Int.ofNat 2467804286504894726, Int.negSucc 2450914369931333263, Int.ofNat 1499272299414667402, Int.negSucc 603498876437754650, Int.ofNat 123646515260942006, Int.ofNat 26603274688298005, Int.negSucc 34708792705594297, Int.ofNat 13666279649141460,
    Int.ofNat 170037285700530, Int.negSucc 3458747135840344, Int.ofNat 1496189499837809, Int.ofNat 475939364859923, Int.negSucc 660495330345782, Int.ofNat 56453473761836, Int.ofNat 217581078423750, Int.negSucc 98515296767366,
    Int.negSucc 50742167112193, Int.ofNat 54780968514919, Int.negSucc 2393245223615, Int.negSucc 21500395126099, Int.ofNat 5801131786932, Int.ofNat 12335405033718, Int.ofNat 392417728021, Int.negSucc 6657893580839,
    Int.ofNat 5821751742971, Int.ofNat 2323473974359, Int.negSucc 12067149116199, Int.negSucc 1000242256793, Int.ofNat 5434719053240, Int.negSucc 4261349114774, Int.ofNat 4151752354092, Int.ofNat 12653607918931,
    Int.negSucc 4829221302437, Int.negSucc 15813410760539, Int.negSucc 849234407625, Int.ofNat 11412546240347, Int.ofNat 4837113030421, Int.negSucc 4638598053480, Int.negSucc 4504759401092, Int.ofNat 357988509778,
    Int.ofNat 2221846086050, Int.ofNat 778778501665, Int.negSucc 506143713980, Int.negSucc 473638250999, Int.negSucc 67428970033, Int.ofNat 106374149627, Int.ofNat 74593861136, Int.ofNat 6698988765,
    Int.negSucc 13960635785, Int.negSucc 8548569931, Int.negSucc 1886010624, Int.ofNat 846664111, Int.ofNat 733828381, Int.ofNat 279415002, Int.ofNat 38928793, Int.negSucc 21272619,
    Int.negSucc 16567934, Int.negSucc 7552060, Int.negSucc 2351000, Int.negSucc 633211, Int.negSucc 134459, Int.negSucc 25904, Int.negSucc 4059, Int.negSucc 586,
    Int.negSucc 69, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 9447276397429505210, Int.negSucc 18119065461791382943, Int.ofNat 15745571628225346898, Int.negSucc 11809568072164995685, Int.ofNat 6795424600445582308, Int.negSucc 1787718153343791737, Int.negSucc 1912493936854655636, Int.ofNat 3527529984958320123,
    Int.negSucc 3266405267898322110, Int.ofNat 2070528396895219700, Int.negSucc 899530258868844491, Int.ofNat 210730182104407431, Int.ofNat 34611541087582637, Int.negSucc 59380846480012914, Int.ofNat 28580842411218654, Int.negSucc 4231759739131653,
    Int.negSucc 4828789936138478, Int.ofNat 3993628352337983, Int.negSucc 470464126714415, Int.negSucc 1131481867598893, Int.ofNat 613716371087012, Int.ofNat 168524244522394, Int.negSucc 278484218729955, Int.ofNat 29145890367644,
    Int.ofNat 97254861294369, Int.negSucc 52121207191865, Int.negSucc 26825902799425, Int.ofNat 37868290245979, Int.negSucc 2372903503317, Int.negSucc 13399551505571, Int.ofNat 11468643051879, Int.ofNat 2656181662048,
    Int.negSucc 2720935949571, Int.negSucc 1352409113558, Int.negSucc 6144101931181, Int.negSucc 567173730681, Int.ofNat 1550073690477, Int.negSucc 1597561430899, Int.ofNat 7073675732249, Int.ofNat 9130314725549,
    Int.negSucc 7367402996797, Int.negSucc 13933454412849, Int.ofNat 1081459477395, Int.ofNat 11559112534897, Int.ofNat 3763158451008, Int.negSucc 5631326147069, Int.negSucc 4116873422001, Int.ofNat 1126982939635,
    Int.ofNat 2172308314503, Int.ofNat 493288774488, Int.negSucc 554040050416, Int.negSucc 446658828696, Int.negSucc 25916082605, Int.ofNat 123984696016, Int.ofNat 61446063453, Int.ofNat 1099683336,
    Int.negSucc 14367313294, Int.negSucc 8141286400, Int.negSucc 916123448, Int.ofNat 900053989, Int.ofNat 706404758, Int.ofNat 234797122, Int.ofNat 14828782, Int.negSucc 21526860,
    Int.negSucc 16594779, Int.negSucc 6287067, Int.negSucc 2027260, Int.negSucc 482646, Int.negSucc 105431, Int.negSucc 18094, Int.negSucc 2902, Int.negSucc 370,
    Int.negSucc 44, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 2739342100562843193, Int.ofNat 4856396297710848048, Int.negSucc 3107284559310950360, Int.ofNat 616718905888863394, Int.ofNat 1946509042962200387, Int.negSucc 3790093665618185747, Int.ofNat 4363510799760136758, Int.negSucc 3691219409648802977,
    Int.ofNat 2350968411150719064, Int.negSucc 1066586060192388261, Int.ofNat 264401770495995608, Int.ofNat 48921519702035877, Int.negSucc 88144992105643392, Int.ofNat 47148736655591808, Int.negSucc 11169854491065766, Int.negSucc 5077108235675269,
    Int.ofNat 7072416961977700, Int.negSucc 2691552166131194, Int.negSucc 1074920174277975, Int.ofNat 1510706482919920, Int.negSucc 269452859239828, Int.negSucc 441886858086943, Int.ofNat 270187566315071, Int.ofNat 54462006220092,
    Int.negSucc 125858024792872, Int.ofNat 23641525109519, Int.ofNat 43466531956972, Int.negSucc 24895005931211, Int.negSucc 13984243182830, Int.ofNat 23361320849886, Int.ofNat 4877933245304, Int.negSucc 14020470041238,
    Int.ofNat 5814798195012, Int.ofNat 2744314383170, Int.negSucc 12965338312826, Int.ofNat 584420522609, Int.ofNat 6088383068192, Int.negSucc 3028575660013, Int.ofNat 6099234945153, Int.ofNat 9611152505786,
    Int.negSucc 9791503714153, Int.negSucc 14190844534288, Int.ofNat 4642572395508, Int.ofNat 12065378939594, Int.ofNat 1212852917681, Int.negSucc 6207752453708, Int.negSucc 3109799175679, Int.ofNat 1530517351655,
    Int.ofNat 2083451113273, Int.ofNat 294303894500, Int.negSucc 678755628065, Int.negSucc 381030669629, Int.ofNat 34498551574, Int.ofNat 118821415727, Int.ofNat 54175536068, Int.negSucc 5225190716,
    Int.negSucc 15722082478, Int.negSucc 6260074222, Int.negSucc 521919452, Int.ofNat 1076147495, Int.ofNat 647985034, Int.ofNat 168264404, Int.ofNat 6343590, Int.negSucc 27166849,
    Int.negSucc 13906645, Int.negSucc 5675842, Int.negSucc 1533383, Int.negSucc 384843, Int.negSucc 72523, Int.negSucc 12975, Int.negSucc 1790, Int.negSucc 236,
    Int.negSucc 24, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1520935210844213350, Int.ofNat 3262788221316649201, Int.negSucc 3822049505825204648, Int.ofNat 4434205636306992085, Int.negSucc 4724839254624987614, Int.ofNat 4404520549483675369, Int.negSucc 3454043239777500256, Int.ofNat 2171480444293860576,
    Int.negSucc 997700125104676635, Int.ofNat 239840867715592802, Int.ofNat 74560036101044040, Int.negSucc 114861122123256912, Int.ofNat 64703978271980742, Int.negSucc 18504698881965023, Int.negSucc 4478924365944718, Int.ofNat 10070823292659815,
    Int.negSucc 5978405768869279, Int.ofNat 5603851839425, Int.ofNat 2390865735182884, Int.negSucc 1243428751562519, Int.negSucc 331249992724201, Int.ofNat 609647431731563, Int.negSucc 133599312342211, Int.negSucc 182552667489065,
    Int.ofNat 131155632612866, Int.ofNat 13815196673452, Int.negSucc 65531290054832, Int.ofNat 25102362822612, Int.ofNat 21722359344290, Int.negSucc 13452491006185, Int.negSucc 2442000280785, Int.ofNat 6689367233259,
    Int.ofNat 2046764550376, Int.negSucc 8863153444766, Int.negSucc 5759940658177, Int.ofNat 5595144637472, Int.negSucc 436536424769, Int.negSucc 1632816318613, Int.ofNat 11043562064224, Int.ofNat 4728494367290,
    Int.negSucc 13563423598782, Int.negSucc 10034905102517, Int.ofNat 7322009669372, Int.ofNat 10527830475947, Int.negSucc 306398590390, Int.negSucc 6519714591532, Int.negSucc 2486019722357, Int.ofNat 2240394673727,
    Int.ofNat 1921788675824, Int.negSucc 87441946389, Int.negSucc 680393356948, Int.negSucc 302584297938, Int.ofNat 65685648414, Int.ofNat 128808071387, Int.ofNat 38390448294, Int.negSucc 11983061146,
    Int.negSucc 14129285823, Int.negSucc 5608531021, Int.ofNat 358219206, Int.ofNat 1108692215, Int.ofNat 537101957, Int.ofNat 139543397, Int.negSucc 20333363, Int.negSucc 23158679,
    Int.negSucc 13657327, Int.negSucc 4276422, Int.negSucc 1259478, Int.negSucc 261698, Int.negSucc 52559, Int.negSucc 7860, Int.negSucc 1143, Int.negSucc 124,
    Int.negSucc 13, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2288263232849511553, Int.negSucc 4545009618705895247, Int.ofNat 4410292801482727543, Int.negSucc 4076832990962803998, Int.ofNat 3462389351671959590, Int.negSucc 2581818770575397727, Int.ofNat 1587291276257425949, Int.negSucc 711850457757325686,
    Int.ofNat 137516421628138486, Int.ofNat 107215043273476081, Int.negSucc 131374090375530856, Int.ofNat 75313409623926532, Int.negSucc 23210593333582660, Int.negSucc 4298071951987381, Int.ofNat 12809459577104346, Int.negSucc 9633913517980307,
    Int.ofNat 2014993503211751, Int.ofNat 2890897265092355, Int.negSucc 2667809113917680, Int.ofNat 284959530065561, Int.ofNat 908692211094745, Int.negSucc 538792331268589, Int.negSucc 103754676976500, Int.ofNat 249319217098082,
    Int.negSucc 73132544446575, Int.negSucc 75747761206350, Int.ofNat 70580273613276, Int.ofNat 7500062845165, Int.negSucc 39092052634570, Int.ofNat 19268993879890, Int.ofNat 15630782606409, Int.negSucc 16044076176279,
    Int.negSucc 70001939829, Int.ofNat 2294401409130, Int.negSucc 8818307461071, Int.ofNat 1146797675314, Int.ofNat 4762423819088, Int.ofNat 732594059066, Int.ofNat 7131803395363, Int.ofNat 2774499123279,
    Int.negSucc 13379952287128, Int.negSucc 8808128376209, Int.ofNat 9903423113211, Int.ofNat 10249954616739, Int.negSucc 3104606480680, Int.negSucc 6765126729775, Int.negSucc 941397670295, Int.ofNat 2536955689452,
    Int.ofNat 1520221573707, Int.negSucc 269578549220, Int.negSucc 725596707448, Int.negSucc 223688814482, Int.ofNat 128961766711, Int.ofNat 111159369772, Int.ofNat 25269798479, Int.negSucc 15039089440,
    Int.negSucc 14760459771, Int.negSucc 3342802801, Int.ofNat 731887449, Int.ofNat 1082352207, Int.ofNat 487275608, Int.ofNat 59190311, Int.negSucc 18354041, Int.negSucc 27156295,
    Int.negSucc 10281501, Int.negSucc 3684432, Int.negSucc 849715, Int.negSucc 193391, Int.negSucc 31381, Int.negSucc 5042, Int.negSucc 586, Int.negSucc 67,
    Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1394240319905438390, Int.ofNat 2701365661553770688, Int.negSucc 2439391711337075014, Int.ofNat 2010876754646055125, Int.negSucc 1456136064133968226, Int.ofNat 862582688058074597, Int.negSucc 347959213818658014, Int.ofNat 8734069052026026,
    Int.ofNat 132183832870122099, Int.negSucc 130957462860326506, Int.ofNat 74161783389306376, Int.negSucc 22383477203811787, Int.negSucc 6179172839576823, Int.ofNat 15744545222512357, Int.negSucc 13001861192090519, Int.ofNat 4272770375641563,
    Int.ofNat 2964664300630464, Int.negSucc 4234711401864182, Int.ofNat 1407781530968824, Int.ofNat 996705566875559, Int.negSucc 1118295681278933, Int.ofNat 173919441051004, Int.ofNat 345954255338470, Int.negSucc 244990870869673,
    Int.negSucc 15827850913948, Int.ofNat 109260379313364, Int.negSucc 46679901935702, Int.negSucc 27781733628978, Int.ofNat 38524724694725, Int.ofNat 6838224304567, Int.negSucc 21783227253081, Int.ofNat 3576762052508,
    Int.ofNat 10521408492407, Int.negSucc 14225210890777, Int.negSucc 6093320560438, Int.ofNat 11598011741228, Int.negSucc 1267917635999, Int.negSucc 1458772000355, Int.ofNat 12383569211220, Int.negSucc 1581587647702,
    Int.negSucc 17430178830592, Int.negSucc 2941079482890, Int.ofNat 12855978825313, Int.ofNat 6636546256518, Int.negSucc 4890564377925, Int.negSucc 5821773577345, Int.negSucc 121200268990, Int.ofNat 2852661317927,
    Int.ofNat 1239949229892, Int.negSucc 650446400276, Int.negSucc 664649416844, Int.negSucc 95807521365, Int.ofNat 137894550364, Int.ofNat 105886200583, Int.ofNat 10842643380, Int.negSucc 21179902393,
    Int.negSucc 11237390181, Int.negSucc 2450792544, Int.ofNat 1254399329, Int.ofNat 1078909089, Int.ofNat 314601502, Int.ofNat 49477512, Int.negSucc 39982936, Int.negSucc 20443783,
    Int.negSucc 9564396, Int.negSucc 2474114, Int.negSucc 647225, Int.negSucc 114232, Int.negSucc 20363, Int.negSucc 2539, Int.negSucc 319, Int.negSucc 27,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 489912845896898421, Int.negSucc 924912366689043218, Int.ofNat 769184111227590842, Int.negSucc 540623738326851194, Int.ofNat 285946034188375601, Int.negSucc 62201494178902371, Int.negSucc 82830953882397550, Int.ofNat 132964382158903078,
    Int.negSucc 110612653275924749, Int.ofNat 59112893319197290, Int.negSucc 14064054759177090, Int.negSucc 11252864363058103, Int.ofNat 19178059164098653, Int.negSucc 15416320280898199, Int.ofNat 5668174611670627, Int.ofNat 3150288071389627,
    Int.negSucc 5761315708243064, Int.ofNat 2819025015049686, Int.ofNat 791637450133137, Int.negSucc 1745888809232091, Int.ofNat 666724087838506, Int.ofNat 342772961500538, Int.negSucc 455831759877914, Int.ofNat 106187593100224,
    Int.ofNat 131508469964147, Int.negSucc 125236452472109, Int.ofNat 13157211777756, Int.ofNat 59883017967114, Int.negSucc 33960930397446, Int.negSucc 9378967624604, Int.ofNat 20501868173816, Int.negSucc 3913526788167,
    Int.negSucc 10029157374564, Int.negSucc 2308315916784, Int.ofNat 1776880552251, Int.ofNat 1342321572240, Int.ofNat 389604692516, Int.ofNat 6428387340811, Int.ofNat 6337626160039, Int.negSucc 7403156941029,
    Int.negSucc 13174241759993, Int.ofNat 686420067246, Int.ofNat 12553398559036, Int.ofNat 5035659059933, Int.negSucc 6738221886003, Int.negSucc 5450481200865, Int.ofNat 1558239292541, Int.ofNat 2906261485005,
    Int.ofNat 537157172133, Int.negSucc 754908424864, Int.negSucc 575946019815, Int.negSucc 25842870336, Int.ofNat 181888290415, Int.ofNat 78999384946, Int.negSucc 5832553885, Int.negSucc 19468672021,
    Int.negSucc 10672593075, Int.negSucc 442631233, Int.ofNat 1526957808, Int.ofNat 843526861, Int.ofNat 281995680, Int.negSucc 23302955, Int.negSucc 29812708, Int.negSucc 21702024,
    Int.negSucc 6409340, Int.negSucc 1969971, Int.negSucc 379548, Int.negSucc 75518, Int.negSucc 10113, Int.negSucc 1387, Int.negSucc 126, Int.negSucc 12,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64961588005157698, Int.ofNat 110711842729449830, Int.negSucc 59051749811791502, Int.negSucc 8500294373546736, Int.ofNat 69508469140482264, Int.negSucc 103741111793995706, Int.ofNat 102380469153581967, Int.negSucc 72510618098137967,
    Int.ofNat 32304068331208185, Int.ofNat 696285314110751, Int.negSucc 18408105962612818, Int.ofNat 21868272610676281, Int.negSucc 15644122808234111, Int.ofNat 4976599050147425, Int.ofNat 4199268567762333, Int.negSucc 7167701139465275,
    Int.ofNat 4049803063637276, Int.ofNat 520202268161036, Int.negSucc 2368148574156980, Int.ofNat 1333520907152551, Int.ofNat 196497094532046, Int.negSucc 672757207734193, Int.ofNat 308226598737483, Int.ofNat 92432847589136,
    Int.negSucc 187983268715861, Int.ofNat 72929331176848, Int.ofNat 54292648410595, Int.negSucc 68472711456961, Int.ofNat 11126092147843, Int.ofNat 38701584264072, Int.negSucc 25226177303092, Int.negSucc 10821843925275,
    Int.ofNat 14557266669370, Int.negSucc 10297832344618, Int.negSucc 5963854634954, Int.ofNat 12462364907080, Int.ofNat 871834313615, Int.negSucc 315695979952, Int.ofNat 7679142446655, Int.negSucc 8081957103962,
    Int.negSucc 15010145530181, Int.ofNat 5841164675026, Int.ofNat 14495767516706, Int.ofNat 168683089732, Int.negSucc 8229493107110, Int.negSucc 3099101617690, Int.ofNat 2367083616680, Int.ofNat 2505005781533,
    Int.ofNat 203121105081, Int.negSucc 972294721367, Int.negSucc 462467107180, Int.ofNat 118072853311, Int.ofNat 161755689980, Int.ofNat 56151175063, Int.negSucc 13644154074, Int.negSucc 22887792367,
    Int.negSucc 6215615270, Int.ofNat 489294438, Int.ofNat 1522239160, Int.ofNat 810073319, Int.ofNat 97287660, Int.negSucc 14457730, Int.negSucc 41670102, Int.negSucc 14531816,
    Int.negSucc 5442543, Int.negSucc 1150837, Int.negSucc 257766, Int.negSucc 37122, Int.negSucc 5568, Int.negSucc 538, Int.negSucc 54, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 29381483699507177, Int.ofNat 61343723950981949, Int.negSucc 66976862767417036, Int.ofNat 70376144601611378, Int.negSucc 65789475287037096, Int.ofNat 50492536731076786, Int.negSucc 27029921600438422, Int.ofNat 2439854269947914,
    Int.ofNat 15672248722964697, Int.negSucc 23236744631175133, Int.ofNat 20905529280314941, Int.negSucc 12198140407305810, Int.ofNat 1610367141057361, Int.ofNat 6264376878726639, Int.negSucc 8171733323472330, Int.ofNat 4525771438171205,
    Int.ofNat 572297703100232, Int.negSucc 2965231898847150, Int.ofNat 1993635250159004, Int.negSucc 8469571130440, Int.negSucc 895461028905659, Int.ofNat 579661326808285, Int.negSucc 1402689823781, Int.negSucc 244450685850181,
    Int.ofNat 165306852139520, Int.ofNat 4608528368417, Int.negSucc 82272244969735, Int.ofNat 52307301406886, Int.ofNat 22522806393871, Int.negSucc 36884394128542, Int.negSucc 99319114700, Int.ofNat 18215136332535,
    Int.negSucc 13150892844699, Int.negSucc 11534465609022, Int.ofNat 13753927667488, Int.ofNat 3087580892118, Int.negSucc 5592650568241, Int.ofNat 10318857515177, Int.ofNat 3040204144390, Int.negSucc 16715169294764,
    Int.negSucc 7395913821119, Int.ofNat 11576223053172, Int.ofNat 10098857523362, Int.negSucc 2784739070178, Int.negSucc 7685756309299, Int.negSucc 2008725984926, Int.ofNat 3380898304781, Int.ofNat 2234821962869,
    Int.negSucc 576681721278, Int.negSucc 945708121967, Int.negSucc 239653661405, Int.ofNat 149284809645, Int.ofNat 165184890544, Int.ofNat 29738778754, Int.negSucc 28469982717, Int.negSucc 16743761840,
    Int.negSucc 4598440859, Int.ofNat 1571664808, Int.ofNat 1635885517, Int.ofNat 451621417, Int.ofNat 91621448, Int.negSucc 62266618, Int.negSucc 27808982, Int.negSucc 13584076,
    Int.negSucc 3177875, Int.negSucc 811036, Int.negSucc 125865, Int.negSucc 20720, Int.negSucc 2129, Int.negSucc 227, Int.negSucc 14, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12041267778129905, Int.negSucc 22980502394086409, Int.ofNat 19399839992590560, Int.negSucc 12823959802578737, Int.ofNat 3395784194551551, Int.ofNat 7388939867139796, Int.negSucc 16698678144574241, Int.ofNat 21566378931477208,
    Int.negSucc 20431525361132481, Int.ofNat 14045404304645406, Int.negSucc 4971280606335259, Int.negSucc 3488450636537551, Int.ofNat 8371849549402817, Int.negSucc 8126269542789300, Int.ofNat 3783712564046707, Int.ofNat 1227216186685331,
    Int.negSucc 3516085911615001, Int.ofNat 2440424792109609, Int.negSucc 145067456568111, Int.negSucc 1099140298446621, Int.ofNat 854198794103407, Int.negSucc 111397724314890, Int.negSucc 296077173165163, Int.ofNat 264250433888643,
    Int.negSucc 56741758726895, Int.negSucc 89594922107156, Int.ofNat 104770203034267, Int.negSucc 17297584322556, Int.negSucc 45922597643753, Int.ofNat 35396393321154, Int.ofNat 3487144091673, Int.negSucc 22141105039380,
    Int.ofNat 2103781174591, Int.ofNat 4082446149033, Int.negSucc 1258032572451, Int.ofNat 4054471737847, Int.ofNat 5299613190303, Int.ofNat 2336018818040, Int.negSucc 3978859524673, Int.negSucc 11463894419186,
    Int.negSucc 3891539098535, Int.ofNat 12280481091847, Int.ofNat 9246710974021, Int.negSucc 6440967242683, Int.negSucc 8021885125964, Int.ofNat 936592112424, Int.ofNat 3818290228389, Int.ofNat 1100395609936,
    Int.negSucc 823690386565, Int.negSucc 854734982506, Int.negSucc 121158947931, Int.ofNat 249246634965, Int.ofNat 122705512531, Int.negSucc 3035967087, Int.negSucc 26131701800, Int.negSucc 16343325188,
    Int.negSucc 885455551, Int.ofNat 2234884544, Int.ofNat 1162452257, Int.ofNat 418897236, Int.negSucc 50330296, Int.negSucc 40669903, Int.negSucc 30342118, Int.negSucc 7952706,
    Int.negSucc 2354081, Int.negSucc 394833, Int.negSucc 71640, Int.negSucc 7826, Int.negSucc 898, Int.negSucc 57, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6002587099255621, Int.negSucc 12460881597568567, Int.ofNat 13723585631490661, Int.negSucc 15387587355690977, Int.ofNat 16717728658122300, Int.negSucc 16698918291115546, Int.ofNat 14449836737907842, Int.negSucc 9731242052096050,
    Int.ofNat 3342026565328094, Int.ofNat 3056760150135061, Int.negSucc 7534328634287958, Int.ofNat 8681211086673630, Int.negSucc 6284186968416628, Int.ofNat 1727401417482183, Int.ofNat 2406941360401287, Int.negSucc 3884873032200888,
    Int.ofNat 2480230731000114, Int.negSucc 62019399458922, Int.negSucc 1305042351555504, Int.ofNat 1089999441106489, Int.negSucc 223096238304417, Int.negSucc 329035886354166, Int.ofNat 348355021069165, Int.negSucc 120238681308889,
    Int.negSucc 75656665959671, Int.ofNat 134873935854905, Int.negSucc 55179273604951, Int.negSucc 41110219866416, Int.ofNat 65664930633873, Int.negSucc 14612187026689, Int.negSucc 35785374295249, Int.ofNat 22415876851239,
    Int.ofNat 108214283457, Int.negSucc 15518996822792, Int.ofNat 15484198490742, Int.ofNat 6576586924027, Int.negSucc 7866623978558, Int.ofNat 6653097090694, Int.negSucc 2509921263733, Int.negSucc 17306821769595,
    Int.ofNat 2779720857676, Int.ofNat 17305444964967, Int.ofNat 2195521164337, Int.negSucc 9607738442173, Int.negSucc 4610721911564, Int.ofNat 2380535298060, Int.ofNat 3377554348989, Int.ofNat 598594869357,
    Int.negSucc 1276959853308, Int.negSucc 702023232389, Int.ofNat 144969441120, Int.ofNat 223250999904, Int.ofNat 82422042986, Int.negSucc 16430549979, Int.negSucc 33330037856, Int.negSucc 8515400650,
    Int.ofNat 948884688, Int.ofNat 2113394635, Int.ofNat 1142423758, Int.ofNat 80186535, Int.negSucc 27102745, Int.negSucc 59524432, Int.negSucc 17860391, Int.negSucc 6302054,
    Int.negSucc 1147004, Int.negSucc 230670, Int.negSucc 26827, Int.negSucc 3308, Int.negSucc 222, Int.negSucc 15, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4382208432646722, Int.ofNat 8550791362365018, Int.negSucc 7851972376418663, Int.ofNat 6547713733849283, Int.negSucc 4488643015000413, Int.ofNat 1660126107314651, Int.ofNat 1692375778874331, Int.negSucc 4944517424185548,
    Int.ofNat 7228252773139408, Int.negSucc 7724415222881393, Int.ofNat 6100866181798189, Int.negSucc 2800277208392948, Int.negSucc 927553525678648, Int.ofNat 3466186417058435, Int.negSucc 3721922324997213, Int.ofNat 1944242152443451,
    Int.ofNat 328828354790478, Int.negSucc 1520663783031943, Int.ofNat 1223349951915460, Int.negSucc 274175828445922, Int.negSucc 376055498280071, Int.ofNat 437926081790463, Int.negSucc 192311364643711, Int.negSucc 43737893371588,
    Int.ofNat 150289010629767, Int.negSucc 100929855876913, Int.negSucc 6435905028652, Int.ofNat 71859013605907, Int.negSucc 40973069517534, Int.negSucc 26082707776784, Int.ofNat 31937640602624, Int.negSucc 5056543096080,
    Int.negSucc 20567381603315, Int.ofNat 15289846453280, Int.ofNat 9346064269313, Int.negSucc 9112914142994, Int.ofNat 6850210113114, Int.ofNat 4740205949065, Int.negSucc 16219183330790, Int.negSucc 8259413043713,
    Int.ofNat 11871403125999, Int.ofNat 11407654472429, Int.negSucc 2156944526196, Int.negSucc 9050901732127, Int.negSucc 3237416097650, Int.ofNat 4129998709885, Int.ofNat 3142590441025, Int.negSucc 725238140868,
    Int.negSucc 1289950450625, Int.negSucc 317661512649, Int.ofNat 199096275405, Int.ofNat 228484970252, Int.ofNat 40266993154, Int.negSucc 43294656567, Int.negSucc 22429607630, Int.negSucc 5385514227,
    Int.ofNat 2481477224, Int.ofNat 2332519054, Int.ofNat 488901069, Int.ofNat 84814754, Int.negSucc 98399146, Int.negSucc 35290522, Int.negSucc 15537478, Int.negSucc 3086110,
    Int.negSucc 693041, Int.negSucc 85931, Int.negSucc 11406, Int.negSucc 799, Int.negSucc 57, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1652649943057615, Int.ofNat 3469708784125719, Int.negSucc 3932377228697953, Int.ofNat 4629745334915291, Int.negSucc 5408938740553313, Int.ofNat 6043138115479414, Int.negSucc 6214946279986158, Int.ofNat 5620335296630399,
    Int.negSucc 4092991385942295, Int.ofNat 1777049653184385, Int.ofNat 803367198671051, Int.negSucc 2853870144173168, Int.ofNat 3608091784395927, Int.negSucc 2798761803632222, Int.ofNat 923465468237214, Int.ofNat 882163195103252,
    Int.negSucc 1634033969961269, Int.ofNat 1166174442685812, Int.negSucc 200455349965052, Int.negSucc 450492664612219, Int.ofNat 513079935973889, Int.negSucc 240761879027228, Int.negSucc 31943833700983, Int.ofNat 172263073167835,
    Int.negSucc 149642633579751, Int.ofNat 34753563899135, Int.ofNat 73874786088503, Int.negSucc 79762811043682, Int.ofNat 6845121458422, Int.ofNat 37679294023253, Int.negSucc 29235858154904, Int.negSucc 8859312133376,
    Int.ofNat 15342968890385, Int.negSucc 676074430784, Int.ofNat 1573328465757, Int.ofNat 6975942373381, Int.negSucc 1684913271520, Int.negSucc 5759844708602, Int.negSucc 7830413259735, Int.negSucc 3800132755330,
    Int.ofNat 11560525753402, Int.ofNat 11092946027540, Int.negSucc 7036424335744, Int.negSucc 10191189155506, Int.ofNat 1227960478854, Int.ofNat 5040480416219, Int.ofNat 1283738390633, Int.negSucc 1145506683498,
    Int.negSucc 1101511771860, Int.negSucc 138000120085, Int.ofNat 357766049923, Int.ofNat 160877538866, Int.negSucc 18027493104, Int.negSucc 36958981065, Int.negSucc 20499902667, Int.ofNat 180668031,
    Int.ofNat 3564990939, Int.ofNat 1374332775, Int.ofNat 444964191, Int.negSucc 121798015, Int.negSucc 58653762, Int.negSucc 35160317, Int.negSucc 7683278, Int.negSucc 1946169,
    Int.negSucc 257776, Int.negSucc 36868, Int.negSucc 2700, Int.negSucc 197, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2087225859790539, Int.negSucc 4124422413820399, Int.ofNat 3956675610418832, Int.negSucc 3625573371235010, Int.ofNat 3064192162231007, Int.negSucc 2215494306949180, Int.ofNat 1063418336296175, Int.ofNat 304882180186935,
    Int.negSucc 1680124136701639, Int.ofNat 2725358788817984, Int.negSucc 3098312799532482, Int.ofNat 2588227801148334, Int.negSucc 1323697244367473, Int.negSucc 213480440832322, Int.ofNat 1326155582193663, Int.negSucc 1542392472593337,
    Int.ofNat 917838640794154, Int.negSucc 30825874107842, Int.negSucc 520860720270006, Int.ofNat 539734324704270, Int.negSucc 251122628481391, Int.negSucc 37876723523039, Int.ofNat 188149873907320, Int.negSucc 175581736654030,
    Int.ofNat 61060185760740, Int.ofNat 74103209326128, Int.negSucc 108360896380122, Int.ofNat 35352644856077, Int.ofNat 42965783283529, Int.negSucc 59246871230762, Int.ofNat 5426798961061, Int.ofNat 25930419057702,
    Int.negSucc 18987042346402, Int.ofNat 8000850630670, Int.ofNat 15064071416491, Int.negSucc 12750796772187, Int.ofNat 165850320949, Int.ofNat 2442213106665, Int.negSucc 15973406883506, Int.ofNat 1640058852229,
    Int.ofNat 19759644973546, Int.ofNat 1936099516891, Int.negSucc 12335019276734, Int.negSucc 4883646534600, Int.ofNat 3585748533805, Int.ofNat 4048085899360, Int.ofNat 512493520953, Int.negSucc 1744455512739,
    Int.negSucc 871773174998, Int.ofNat 290716912311, Int.ofNat 308441017206, Int.ofNat 80062519836, Int.negSucc 33256551549, Int.negSucc 45039044630, Int.negSucc 8180165168, Int.ofNat 3259549692,
    Int.ofNat 2793791664, Int.ofNat 1292862801, Int.negSucc 52905295, Int.negSucc 71630879, Int.negSucc 72556517, Int.negSucc 17656439, Int.negSucc 5114969, Int.negSucc 725560,
    Int.negSucc 111980, Int.negSucc 8563, Int.negSucc 646, Int.negSucc 17, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 245362041511232, Int.negSucc 560621350330043, Int.ofNat 766661485404749, Int.negSucc 1093402421795086, Int.ofNat 1507276643466922, Int.negSucc 1947474954214823, Int.ofNat 2316516022402539, Int.negSucc 2492034510473304,
    Int.ofNat 2343892794449854, Int.negSucc 1802650744584432, Int.ofNat 902110392149140, Int.ofNat 151380241049443, Int.negSucc 1044974734689953, Int.ofNat 1441586760206955, Int.negSucc 1217361704865684, Int.ofNat 530433684369347,
    Int.ofNat 192623173456900, Int.negSucc 583274769972608, Int.ofNat 534624729731741, Int.negSucc 238539215015599, Int.negSucc 47980840569090, Int.ofNat 202114422892419, Int.negSucc 193406717578178, Int.ofNat 85313423540654,
    Int.ofNat 59602363600033, Int.negSucc 119496814639992, Int.ofNat 59325795045565, Int.ofNat 32877754914622, Int.negSucc 71729065544023, Int.ofNat 18726344796282, Int.ofNat 30263879132333, Int.negSucc 29849719284052,
    Int.ofNat 6294848725802, Int.ofNat 21385689110483, Int.negSucc 13296088198589, Int.negSucc 519530914859, Int.ofNat 7562398264451, Int.negSucc 16213964251989, Int.negSucc 7560738825056, Int.ofNat 15904369248848,
    Int.ofNat 10909318693284, Int.negSucc 5275124997408, Int.negSucc 10059134861651, Int.negSucc 2561230322587, Int.ofNat 5447973924896, Int.ofNat 3643463672102, Int.negSucc 1411592210181, Int.negSucc 1738494000954,
    Int.negSucc 188097004655, Int.ofNat 349355961940, Int.ofNat 269306885835, Int.ofNat 21899522023, Int.negSucc 69717954113, Int.negSucc 25691862461, Int.negSucc 2004485722, Int.ofNat 4238513726,
    Int.ofNat 2885042901, Int.ofNat 275254971, Int.negSucc 20907822, Int.negSucc 134862008, Int.negSucc 37270491, Int.negSucc 12595166, Int.negSucc 1919526, Int.negSucc 320206,
    Int.negSucc 25546, Int.negSucc 1993, Int.negSucc 54, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 951695023826309, Int.ofNat 1896945792182963, Int.negSucc 1880854999677976, Int.ofNat 1825734276033192, Int.negSucc 1712544961773563, Int.ofNat 1494524602109565, Int.negSucc 1154267307962978, Int.ofNat 668511458309488,
    Int.negSucc 83838468585662, Int.negSucc 531026203361339, Int.ofNat 1022953298608044, Int.negSucc 1261626839892366, Int.ofNat 1132751366469211, Int.negSucc 682124680272967, Int.ofNat 71642656761898, Int.ofNat 426891263035852,
    Int.negSucc 620316157633708, Int.ofNat 488743842846938, Int.negSucc 181489592174942, Int.negSucc 93543666005339, Int.ofNat 239078783428500, Int.negSucc 221674221796724, Int.ofNat 102316246524949, Int.ofNat 53864221849989,
    Int.negSucc 136390501358698, Int.ofNat 92562279082454, Int.ofNat 11172856599551, Int.negSucc 76833410001764, Int.ofNat 42344514769595, Int.ofNat 14708079413686, Int.negSucc 34529727262123, Int.ofNat 13386486676135,
    Int.ofNat 15680547334859, Int.negSucc 7078163637965, Int.ofNat 2908399591424, Int.negSucc 61587291401, Int.negSucc 10667899247715, Int.negSucc 5228459164753, Int.ofNat 2774776193145, Int.ofNat 11152796849662,
    Int.ofNat 8380663174396, Int.negSucc 9114554257407, Int.negSucc 11073626453420, Int.ofNat 3185902965070, Int.ofNat 6668976236788, Int.ofNat 573211057615, Int.negSucc 2001650980889, Int.negSucc 1141786156813,
    Int.ofNat 63228675454, Int.ofNat 499780694068, Int.ofNat 162008461942, Int.negSucc 67852065162, Int.negSucc 50732112319, Int.negSucc 17458285865, Int.ofNat 3960909345, Int.ofNat 5236945724,
    Int.ofNat 1143584538, Int.ofNat 220522959, Int.negSucc 220180938, Int.negSucc 71606985, Int.negSucc 29079352, Int.negSucc 4780554, Int.negSucc 863533, Int.negSucc 71819,
    Int.negSucc 5789, Int.negSucc 161, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 136109473207921, Int.negSucc 246462954914032, Int.ofNat 155452651321356, Int.negSucc 13923659392770, Int.negSucc 187125071273882, Int.ofNat 421044266546830, Int.negSucc 675809355443299, Int.ofNat 896508262554029,
    Int.negSucc 1041373473220319, Int.ofNat 1041020021409774, Int.negSucc 869132163834711, Int.ofNat 523631788003512, Int.negSucc 84557617762194, Int.negSucc 327210185480542, Int.ofNat 571591795339073, Int.negSucc 572005324641193,
    Int.ofNat 361814495277575, Int.negSucc 60852119116680, Int.negSucc 178938262716516, Int.ofNat 282050567176387, Int.negSucc 229252599625224, Int.ofNat 84186001981531, Int.ofNat 81522439855740, Int.negSucc 162209545592282,
    Int.ofNat 116542149543871, Int.ofNat 3472621657848, Int.negSucc 93501441679275, Int.ofNat 70840392131712, Int.negSucc 3257220834173, Int.negSucc 44991708281193, Int.ofNat 35159886309244, Int.ofNat 5329598639140,
    Int.negSucc 10097991932121, Int.ofNat 14708908795644, Int.negSucc 9717233673953, Int.negSucc 10003110578946, Int.ofNat 5796480470888, Int.negSucc 8407120853517, Int.ofNat 1786739884175, Int.ofNat 19786823442061,
    Int.negSucc 991344651094, Int.negSucc 16352287704116, Int.negSucc 2934747648995, Int.ofNat 6845307365707, Int.ofNat 3900972769859, Int.negSucc 707126865283, Int.negSucc 2249209540522, Int.negSucc 740088653298,
    Int.ofNat 611118929099, Int.ofNat 384704355205, Int.ofNat 5744011903, Int.negSucc 69897567903, Int.negSucc 48203323555, Int.negSucc 1676105072, Int.ofNat 7580800099, Int.ofNat 2898650526,
    Int.ofNat 899132523, Int.negSucc 297235653, Int.negSucc 123004166, Int.negSucc 62973665, Int.negSucc 11223689, Int.negSucc 2199741, Int.negSucc 190579, Int.negSucc 15861,
    Int.negSucc 450, Int.negSucc 24, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 415944343378954, Int.negSucc 840598925153081, Int.ofNat 853768350773711, Int.negSucc 874285230030413, Int.ofNat 878753083509801, Int.negSucc 860994362732599, Int.ofNat 790443192645908, Int.negSucc 661412525878493,
    Int.ofNat 454298475913937, Int.negSucc 190757901255352, Int.negSucc 106596129292018, Int.ofNat 368841717222527, Int.negSucc 537832569248098, Int.ofNat 552775628027669, Int.negSucc 411705681030162, Int.ofNat 164828510830340,
    Int.ofNat 94216701417911, Int.negSucc 261010249759545, Int.ofNat 296642398194238, Int.negSucc 193362614483745, Int.ofNat 32076224620540, Int.ofNat 122949445549688, Int.negSucc 177069407687043, Int.ofNat 111123899190014,
    Int.ofNat 14728522712776, Int.negSucc 110594993435274, Int.ofNat 85441981862615, Int.negSucc 5837454594093, Int.negSucc 57623392196781, Int.ofNat 53225937797630, Int.ofNat 1539519987040, Int.negSucc 22658022050299,
    Int.ofNat 25331526961607, Int.negSucc 8627695259532, Int.negSucc 14300919778516, Int.ofNat 11969543205827, Int.negSucc 10951188067431, Int.negSucc 7751644589411, Int.ofNat 21459830107771, Int.ofNat 8651814456598,
    Int.negSucc 13452661056475, Int.negSucc 9661280496053, Int.ofNat 2053175277735, Int.ofNat 6831232012960, Int.ofNat 2618475625035, Int.negSucc 2731939661631, Int.negSucc 2002163724848, Int.ofNat 347799222768,
    Int.ofNat 602227240283, Int.ofNat 199917655352, Int.negSucc 51488039740, Int.negSucc 94270191318, Int.negSucc 18127517583, Int.ofNat 7541986331, Int.ofNat 5739771393, Int.ofNat 2412757377,
    Int.negSucc 267977500, Int.negSucc 181657603, Int.negSucc 127917509, Int.negSucc 24872501, Int.negSucc 5300660, Int.negSucc 478016, Int.negSucc 41042, Int.negSucc 1187,
    Int.negSucc 66, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 195411171267463, Int.ofNat 374328239659656, Int.negSucc 342890764041135, Int.ofNat 276200990486789, Int.negSucc 190966904968749, Int.ofNat 69404091717430, Int.ofNat 66946755009869, Int.negSucc 223244516672654,
    Int.ofNat 365588419015555, Int.negSucc 479438238416866, Int.ofNat 525383335273440, Int.negSucc 485648849037761, Int.ofNat 353769342188482, Int.negSucc 148976986473834, Int.negSucc 67696527427831, Int.ofNat 245331030380016,
    Int.negSucc 309923616791121, Int.ofNat 266887543038059, Int.negSucc 121203569646175, Int.negSucc 41075234967123, Int.ofNat 161411387252113, Int.negSucc 179007214504643, Int.ofNat 89337103179131, Int.ofNat 32365538512141,
    Int.negSucc 115993597923622, Int.ofNat 86931787766113, Int.negSucc 3418461912741, Int.negSucc 61047513131771, Int.ofNat 56407468013917, Int.ofNat 1784406515, Int.negSucc 28095790835870, Int.ofNat 27750268068392,
    Int.negSucc 1607951866383, Int.negSucc 14701746713253, Int.ofNat 6525960827862, Int.negSucc 9351142509902, Int.negSucc 7143650681378, Int.ofNat 14398833194408, Int.ofNat 11389861074670, Int.negSucc 2625545820812,
    Int.negSucc 11841521048498, Int.negSucc 7062793764549, Int.ofNat 6851546139855, Int.ofNat 7198103403013, Int.negSucc 1647355046845, Int.negSucc 3215105395720, Int.negSucc 524455712432, Int.ofNat 610788092539,
    Int.ofNat 530981165161, Int.ofNat 53542488285, Int.negSucc 142854051312, Int.negSucc 50801307226, Int.ofNat 273048323, Int.ofNat 9240308721, Int.ofNat 5280816309, Int.ofNat 88660228,
    Int.negSucc 206451360, Int.negSucc 243609198, Int.negSucc 52087623, Int.negSucc 12098165, Int.negSucc 1134766, Int.negSucc 100450, Int.negSucc 2960, Int.negSucc 170,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 176317868185043, Int.ofNat 357874435984797, Int.negSucc 376841756225488, Int.ofNat 402782713630231, Int.negSucc 433538945701620, Int.ofNat 459492099834652, Int.negSucc 470904308146222, Int.ofNat 457747642860513,
    Int.negSucc 405353353339226, Int.ofNat 313366160129057, Int.negSucc 174841192729672, Int.ofNat 16008502242005, Int.ofNat 149219983180343, Int.negSucc 267960121933655, Int.ofNat 322981616188034, Int.negSucc 279040793127872,
    Int.ofNat 163573287712228, Int.negSucc 3240618058675, Int.negSucc 132839614849477, Int.ofNat 197185065053718, Int.negSucc 165221462592329, Int.ofNat 54452145590503, Int.ofNat 61627348026884, Int.negSucc 124354602313483,
    Int.ofNat 86932407965701, Int.negSucc 4588091867941, Int.negSucc 61612543752171, Int.ofNat 58707159209918, Int.negSucc 7793350654331, Int.negSucc 21480592701545, Int.ofNat 29061664549499, Int.negSucc 3589019880656,
    Int.negSucc 8454655483068, Int.negSucc 1385617902704, Int.negSucc 11755877908004, Int.ofNat 3069405145827, Int.ofNat 6653966332907, Int.ofNat 3990219028018, Int.ofNat 10120519014469, Int.negSucc 6503690774564,
    Int.negSucc 16585483992684, Int.ofNat 2435881323078, Int.ofNat 10858893958897, Int.ofNat 1457433098776, Int.negSucc 3439395598168, Int.negSucc 2014562517149, Int.ofNat 125535868987, Int.ofNat 933139048381,
    Int.ofNat 294973568120, Int.negSucc 160404509675, Int.negSucc 100445792503, Int.negSucc 21894212349, Int.ofNat 11561800810, Int.ofNat 9984528595, Int.ofNat 1184273623, Int.negSucc 92565061,
    Int.negSucc 434487082, Int.negSucc 103191767, Int.negSucc 26185081, Int.negSucc 2552551, Int.negSucc 232817, Int.negSucc 6986, Int.negSucc 412, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 154255174587396, Int.negSucc 303624215084701, Int.ofNat 289844615333306, Int.negSucc 264008562681191, Int.ofNat 225810210365120, Int.negSucc 170760100646503, Int.ofNat 100784254963997, Int.negSucc 13623494734795,
    Int.negSucc 80700321742035, Int.ofNat 177461411700349, Int.negSucc 254499569924888, Int.ofNat 302035556702443, Int.negSucc 294476952974988, Int.ofNat 235503300703450, Int.negSucc 120423708366871, Int.negSucc 12073694422089,
    Int.ofNat 137052154313849, Int.negSucc 201562094139522, Int.ofNat 192325647676285, Int.negSucc 107481746838408, Int.negSucc 13531987205415, Int.ofNat 106152447145656, Int.negSucc 136735566893524, Int.ofNat 75464655264249,
    Int.ofNat 8369955316138, Int.negSucc 72870323714354, Int.ofNat 69512390922544, Int.negSucc 14385250828154, Int.negSucc 19102024066526, Int.ofNat 37444830576815, Int.negSucc 15795397713935, Int.negSucc 3843282058500,
    Int.ofNat 940570760839, Int.negSucc 18582806207718, Int.ofNat 11584029264487, Int.ofNat 4512862721942, Int.negSucc 7539577823131, Int.ofNat 17802949819813, Int.ofNat 3796568224477, Int.negSucc 21535492827584,
    Int.negSucc 5224277608774, Int.ofNat 10980758132249, Int.ofNat 5882157908899, Int.negSucc 1679833433160, Int.negSucc 3715531487603, Int.negSucc 1090469997073, Int.ofNat 1221387759847, Int.ofNat 687792469386,
    Int.negSucc 89897657089, Int.negSucc 155882744836, Int.negSucc 68502429803, Int.ofNat 8477421719, Int.ofNat 16615367336, Int.ofNat 3677453974, Int.ofNat 374280102, Int.negSucc 724326268,
    Int.negSucc 193589695, Int.negSucc 53802237, Int.negSucc 5446363, Int.negSucc 511593, Int.negSucc 15630, Int.negSucc 946, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 65747846097577, Int.negSucc 134835906914414, Int.ofNat 148657433641616, Int.negSucc 167382623354058, Int.ofNat 194346299044725, Int.negSucc 219794133839860, Int.ofNat 247192473584973, Int.negSucc 260263079004921,
    Int.ofNat 264378354368532, Int.negSucc 237629270149753, Int.ofNat 193176822468394, Int.negSucc 111108043024787, Int.ofNat 21414640632315, Int.ofNat 83355479491777, Int.negSucc 157707653565091, Int.ofNat 199842830165565,
    Int.negSucc 178674923393143, Int.ofNat 106161715642807, Int.negSucc 5291174802242, Int.negSucc 94924183753077, Int.ofNat 133938697839916, Int.negSucc 119985360576729, Int.ofNat 35930863096608, Int.ofNat 44111137564386,
    Int.negSucc 86922191890536, Int.ofNat 71652495129369, Int.negSucc 6014794982681, Int.negSucc 31307659172928, Int.ofNat 46937241820614, Int.negSucc 22574585095131, Int.negSucc 7644541008469, Int.ofNat 12195458146936,
    Int.negSucc 22570607763436, Int.ofNat 9247820790473, Int.ofNat 6292083014840, Int.negSucc 12963990236795, Int.ofNat 18420829218417, Int.ofNat 11907145783727, Int.negSucc 19487674757488, Int.negSucc 12105554212671,
    Int.ofNat 6182276376940, Int.ofNat 9651852761735, Int.ofNat 2480739112979, Int.negSucc 4782967762312, Int.negSucc 3034408847584, Int.ofNat 1102110446918, Int.ofNat 1166863097384, Int.ofNat 140775162731,
    Int.negSucc 186204145500, Int.negSucc 148131149714, Int.negSucc 7443162801, Int.ofNat 24329285041, Int.ofNat 8481947181, Int.ofNat 1569888311, Int.negSucc 1125043172, Int.negSucc 344233156,
    Int.negSucc 105046914, Int.negSucc 11033663, Int.negSucc 1066887, Int.negSucc 33189, Int.negSucc 2062, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 97543727071177, Int.ofNat 199963557488150, Int.negSucc 189044013681070, Int.ofNat 186735783620511, Int.negSucc 165734244290603, Int.ofNat 150463021103429, Int.negSucc 112542525989810, Int.ofNat 78029063194055,
    Int.negSucc 20643687024303, Int.negSucc 30279342236528, Int.ofNat 93396287757595, Int.negSucc 137416515979405, Int.ofNat 169789619866719, Int.negSucc 167676240837602, Int.ofNat 132411393659399, Int.negSucc 69435304546335,
    Int.negSucc 16113398834117, Int.ofNat 82794206189161, Int.negSucc 129245437079085, Int.ofNat 111929609203059, Int.negSucc 61877750994652, Int.negSucc 17825841633688, Int.ofNat 75066580011090, Int.negSucc 82902934611595,
    Int.ofNat 49774400777676, Int.ofNat 14011796032677, Int.negSucc 44151037121619, Int.ofNat 45850749013728, Int.negSucc 14496744389039, Int.negSucc 14846507145205, Int.ofNat 18521549714317, Int.negSucc 19495852145127,
    Int.negSucc 143360481381, Int.ofNat 5730849127794, Int.negSucc 7721910179450, Int.ofNat 16189829382895, Int.ofNat 11387071298531, Int.negSucc 12578278989726, Int.negSucc 13503631460716, Int.negSucc 2432714093708,
    Int.ofNat 10274486650293, Int.ofNat 8370338914528, Int.negSucc 4189225054407, Int.negSucc 5313666351663, Int.ofNat 253689922067, Int.ofNat 1555856550640, Int.ofNat 596865489469, Int.negSucc 136795209727,
    Int.negSucc 263853696747, Int.negSucc 46921398313, Int.ofNat 30725691288, Int.ofNat 16683999274, Int.ofNat 4072508830, Int.negSucc 1619586230, Int.negSucc 580694037, Int.negSucc 195069026,
    Int.negSucc 21241763, Int.negSucc 2113485, Int.negSucc 66943, Int.negSucc 4268, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11475802081727, Int.ofNat 29451735313441, Int.negSucc 33138462447430, Int.ofNat 49170057808069, Int.negSucc 62103729207548, Int.ofNat 84709975300511, Int.negSucc 102577938763264, Int.ofNat 123808458761996,
    Int.negSucc 136155020399625, Int.ofNat 141399964346567, Int.negSucc 132584837867105, Int.ofNat 106421502745482, Int.negSucc 67274668887748, Int.ofNat 11600463344037, Int.ofNat 39965447544018, Int.negSucc 88885701209156,
    Int.ofNat 105493356390021, Int.negSucc 98920950865214, Int.ofNat 53657260527911, Int.ofNat 761023500078, Int.negSucc 53922134720921, Int.ofNat 75471732410492, Int.negSucc 58720735370000, Int.ofNat 18829027619540,
    Int.ofNat 28986473555927, Int.negSucc 41080883075992, Int.ofNat 34730295444106, Int.negSucc 2582914377690, Int.negSucc 16135497383608, Int.ofNat 12312518074810, Int.negSucc 14313771244044, Int.negSucc 4298490644039,
    Int.ofNat 372507650022, Int.ofNat 2304477611068, Int.ofNat 16842071845386, Int.ofNat 1987137945610, Int.negSucc 5934140763708, Int.negSucc 7253514511112, Int.negSucc 11604398443942, Int.ofNat 6121930981793,
    Int.ofNat 14286063081339, Int.negSucc 1201584270219, Int.negSucc 7171190731458, Int.negSucc 1537362253693, Int.ofNat 1581310647970, Int.ofNat 1306318500282, Int.ofNat 65524660618, Int.negSucc 408428170357,
    Int.negSucc 122733284898, Int.ofNat 31423188347, Int.ofNat 29341906074, Int.ofNat 8664951081, Int.negSucc 2142006988, Int.negSucc 930147310, Int.negSucc 344798063, Int.negSucc 38891930,
    Int.negSucc 3980426, Int.negSucc 128377, Int.negSucc 8393, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 58461547523682, Int.negSucc 115043776449646, Int.ofNat 116442321241275, Int.negSucc 113451972208375, Int.ofNat 112057595652359, Int.negSucc 104564063048917, Int.ofNat 95655668257705, Int.negSucc 78813943481986,
    Int.ofNat 57637740396275, Int.negSucc 29152453431102, Int.negSucc 3470932884724, Int.ofNat 36447759932507, Int.negSucc 67504844091044, Int.ofNat 84672249602774, Int.negSucc 91445286967956, Int.ofNat 71938166879058,
    Int.negSucc 44436189721312, Int.negSucc 2686902402319, Int.ofNat 35958897984785, Int.negSucc 62117584971890, Int.ofNat 57374812109563, Int.negSucc 31481488030625, Int.ofNat 1545348947255, Int.ofNat 32516457414150,
    Int.negSucc 28908846067667, Int.ofNat 25143758291726, Int.negSucc 2001333902402, Int.negSucc 11308472864549, Int.ofNat 2734330882003, Int.negSucc 14705135643996, Int.ofNat 2978003816527, Int.negSucc 5302595969154,
    Int.ofNat 6378190388853, Int.ofNat 21984741186218, Int.negSucc 9649676712839, Int.negSucc 3752108531783, Int.ofNat 4353818463401, Int.negSucc 17830554526932, Int.negSucc 2380706780644, Int.ofNat 18264421071528,
    Int.ofNat 4144101175256, Int.negSucc 7753779210734, Int.negSucc 4241605881179, Int.ofNat 950602057380, Int.ofNat 2233741978651, Int.ofNat 494913827484, Int.negSucc 561769867485, Int.negSucc 246849550188,
    Int.ofNat 20208442849, Int.ofNat 47181577179, Int.ofNat 16266481162, Int.negSucc 2562010084, Int.negSucc 1415981772, Int.negSucc 580535469, Int.negSucc 67769311, Int.negSucc 7132427,
    Int.negSucc 234244, Int.negSucc 15704, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11048304201974, Int.ofNat 22987785131044, Int.negSucc 16585189969365, Int.ofNat 11473164557692, Int.negSucc 20937391671, Int.negSucc 11360918686146, Int.ofNat 26341941914763, Int.negSucc 42477687207395,
    Int.ofNat 56385344581837, Int.negSucc 71891451380787, Int.ofNat 75827702071867, Int.negSucc 81425864114420, Int.ofNat 65584543159639, Int.negSucc 54042728787498, Int.ofNat 18478580565772, Int.ofNat 4216659000072,
    Int.negSucc 38914151220736, Int.ofNat 51145747046146, Int.negSucc 54366701971349, Int.ofNat 42142076025168, Int.negSucc 10559074506427, Int.negSucc 5459778517739, Int.ofNat 33557361873335, Int.negSucc 25884806480752,
    Int.ofNat 22644870738521, Int.negSucc 9802343011076, Int.negSucc 9264968052342, Int.ofNat 3846794650733, Int.negSucc 21410390445605, Int.ofNat 14332973850367, Int.negSucc 5038440422779, Int.negSucc 659665410052,
    Int.ofNat 28181305960428, Int.negSucc 15004950462354, Int.negSucc 6490050758217, Int.ofNat 15609903361522, Int.negSucc 19506673804734, Int.negSucc 12605213662028, Int.ofNat 19177875811152, Int.ofNat 10861526798690,
    Int.negSucc 6541203115498, Int.negSucc 7527367297306, Int.negSucc 519494610794, Int.ofNat 3274218657199, Int.ofNat 1198365660312, Int.negSucc 693304788629, Int.negSucc 426287625522, Int.negSucc 9915407011,
    Int.ofNat 70258074760, Int.ofNat 27772682111, Int.negSucc 2684593753, Int.negSucc 2050582084, Int.negSucc 931675796, Int.negSucc 112456959, Int.negSucc 12167942, Int.negSucc 406960,
    Int.negSucc 27972, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34652614964942, Int.ofNat 63904412519839, Int.negSucc 71186535244069, Int.ofNat 66664285837063, Int.negSucc 75233607750348, Int.ofNat 69082460374642, Int.negSucc 76550282944920, Int.ofNat 65032192055433,
    Int.negSucc 67472848374929, Int.ofNat 47102438179591, Int.negSucc 40939814690858, Int.ofNat 12175249482252, Int.ofNat 1801425602704, Int.negSucc 29973516525360, Int.ofNat 43331767177589, Int.negSucc 54102251069860,
    Int.ofNat 55109558254684, Int.negSucc 37055894821433, Int.ofNat 24623084130161, Int.ofNat 9835713643831, Int.negSucc 19425450568912, Int.ofNat 38461712368102, Int.negSucc 32119777475827, Int.ofNat 20051824381997,
    Int.negSucc 9306823034684, Int.negSucc 16166847443837, Int.ofNat 16380526311622, Int.negSucc 27595172746838, Int.ofNat 16981850609169, Int.ofNat 2729586571699, Int.negSucc 13573027169210, Int.ofNat 30893325918509,
    Int.negSucc 10237865420357, Int.negSucc 11484315849039, Int.ofNat 20831348501169, Int.negSucc 17616497751068, Int.negSucc 20844365291415, Int.ofNat 17426669066544, Int.ofNat 17279477364700, Int.negSucc 3710550049809,
    Int.negSucc 10823297828254, Int.negSucc 2774796905344, Int.ofNat 4275501373506, Int.ofNat 2165603306309, Int.negSucc 770179676530, Int.negSucc 658775749128, Int.negSucc 64727705971, Int.ofNat 97698993488,
    Int.ofNat 43807916077, Int.negSucc 2275090905, Int.negSucc 2827862765, Int.negSucc 1426028693, Int.negSucc 177813591, Int.negSucc 19775756, Int.negSucc 673612, Int.negSucc 47469,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19017507664421, Int.negSucc 45440699928254, Int.ofNat 35107520393772, Int.negSucc 39173578565615, Int.ofNat 25756627264133, Int.negSucc 25501740910524, Int.ofNat 8965229142012, Int.negSucc 3595380559663,
    Int.negSucc 14601796547336, Int.ofNat 24166059077788, Int.negSucc 39458697310308, Int.ofNat 49043221343413, Int.negSucc 53633933184521, Int.ofNat 56462356734273, Int.negSucc 43455994998006, Int.ofNat 35300761650989,
    Int.negSucc 7312818811149, Int.negSucc 6338685145204, Int.ofNat 32140713195106, Int.negSucc 37171992884768, Int.ofNat 40173718670869, Int.negSucc 29335144515971, Int.ofNat 8224898554140, Int.ofNat 6112595643834,
    Int.negSucc 28332764080901, Int.ofNat 26625958157010, Int.negSucc 26232173667411, Int.ofNat 6518414304492, Int.ofNat 14232243774984, Int.negSucc 21912724969219, Int.ofNat 28378137923121, Int.ofNat 1201269007848,
    Int.negSucc 15898468965919, Int.ofNat 17795593610986, Int.negSucc 14469636095960, Int.negSucc 24102333711449, Int.ofNat 14681151446272, Int.ofNat 21657564924830, Int.negSucc 189333974440, Int.negSucc 13486775346799,
    Int.negSucc 5466135387375, Int.ofNat 5082739280527, Int.ofNat 3310178085759, Int.negSucc 769324640006, Int.negSucc 929849439207, Int.negSucc 146239349287, Int.ofNat 127650130427, Int.ofNat 64434116988,
    Int.negSucc 1113775589, Int.negSucc 3717948823, Int.negSucc 2082795360, Int.negSucc 268032187, Int.negSucc 30635193, Int.negSucc 1062886, Int.negSucc 76788, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16519999308469, Int.negSucc 35139995451571, Int.ofNat 35466848654493, Int.negSucc 39417486164373, Int.ofNat 41985306424680, Int.negSucc 46364840164426, Int.ofNat 49988116177354, Int.negSucc 52258340878988,
    Int.ofNat 54480536384926, Int.negSucc 51094885155952, Int.ofNat 48644646146351, Int.negSucc 36461796137770, Int.ofNat 27368201598508, Int.negSucc 6870367686689, Int.negSucc 6024061756255, Int.ofNat 27468409497286,
    Int.negSucc 35022419683959, Int.ofNat 44797567141445, Int.negSucc 37582997662436, Int.ofNat 27864864241032, Int.negSucc 8819018787328, Int.negSucc 12380555544638, Int.ofNat 23603246852983, Int.negSucc 36434636799274,
    Int.ofNat 22640181793980, Int.negSucc 15662997279373, Int.negSucc 8998664753681, Int.ofNat 24420716108486, Int.negSucc 19475210623630, Int.ofNat 21766362034268, Int.ofNat 11727300538860, Int.negSucc 18835270121757,
    Int.ofNat 8808581611736, Int.negSucc 11656919233625, Int.negSucc 21503401054459, Int.ofNat 12785162075191, Int.ofNat 22850611010003, Int.ofNat 2697656223095, Int.negSucc 15003957076506, Int.negSucc 8012412833376,
    Int.ofNat 5586193952402, Int.ofNat 4473819899529, Int.negSucc 688483088634, Int.negSucc 1212910734856, Int.negSucc 250451812546, Int.ofNat 157489912313, Int.ofNat 88897827040, Int.ofNat 927659084,
    Int.negSucc 4666465951, Int.negSucc 2904162289, Int.negSucc 385340119, Int.negSucc 45257241, Int.negSucc 1599546, Int.negSucc 118472, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22722852148742, Int.ofNat 43862331640197, Int.negSucc 44138378526764, Int.ofNat 41325717132236, Int.negSucc 39514691343116, Int.ofNat 34984844567893, Int.negSucc 29780382398509, Int.ofNat 22972391552239,
    Int.negSucc 13188080128984, Int.ofNat 4467541883513, Int.ofNat 9681622922884, Int.negSucc 17700321035964, Int.ofNat 33060412151273, Int.negSucc 35061087933996, Int.ofNat 45259871291228, Int.negSucc 35874649114281,
    Int.ofNat 34409011737698, Int.negSucc 14858105754611, Int.ofNat 1299991073235, Int.ofNat 15187772547235, Int.negSucc 31564097487252, Int.ofNat 26905406478806, Int.negSucc 33169845819585, Int.ofNat 7008016095780,
    Int.ofNat 803772243947, Int.negSucc 17846581935646, Int.ofNat 29894744488862, Int.negSucc 8899030259967, Int.ofNat 12658239434487, Int.ofNat 15445441431966, Int.negSucc 20801676270036, Int.negSucc 1115207033530,
    Int.negSucc 9013477892776, Int.negSucc 14545834552022, Int.ofNat 12565921679181, Int.ofNat 20702441400034, Int.ofNat 3836142842241, Int.negSucc 15132760704830, Int.negSucc 9779060699678, Int.ofNat 5749044873428,
    Int.ofNat 5458225543134, Int.negSucc 550472461705, Int.negSucc 1472961422824, Int.negSucc 366479869388, Int.ofNat 184280056575, Int.ofNat 115515478876, Int.ofNat 3809260109, Int.negSucc 5599902762,
    Int.negSucc 3867469152, Int.negSucc 528571652, Int.negSucc 63784958, Int.negSucc 2296837, Int.negSucc 174418, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3223099040128, Int.ofNat 10175103581715, Int.negSucc 8339015550248, Int.ofNat 14698596449519, Int.negSucc 13771011829791, Int.ofNat 23148990604868, Int.negSucc 21723895549547, Int.ofNat 33708486081539,
    Int.negSucc 29741097171588, Int.ofNat 42469471773979, Int.negSucc 33517741617221, Int.ofNat 43347058196542, Int.negSucc 27993572598737, Int.ofNat 30410786974007, Int.negSucc 11101222574893, Int.ofNat 3492140895641,
    Int.ofNat 11077572593006, Int.negSucc 25963189572460, Int.ofNat 23763211901420, Int.negSucc 37236801436749, Int.ofNat 14752817215850, Int.negSucc 17489636978356, Int.negSucc 7638085067256, Int.ofNat 17334734459614,
    Int.negSucc 15557493780772, Int.ofNat 28733435458826, Int.ofNat 1910452945849, Int.ofNat 1998668172411, Int.ofNat 11819776991718, Int.negSucc 21777628714666, Int.negSucc 7438277506306, Int.negSucc 5364072277588,
    Int.negSucc 6173958355721, Int.ofNat 13384441972338, Int.ofNat 16017139170009, Int.ofNat 2856353433778, Int.negSucc 13937724408417, Int.negSucc 10303575380237, Int.ofNat 5603037938135, Int.ofNat 6076694208923,
    Int.negSucc 397254805192, Int.negSucc 1673426922694, Int.negSucc 477816287085, Int.ofNat 205320561509, Int.ofNat 141778825421, Int.ofNat 7276131255, Int.negSucc 6436593191, Int.negSucc 4920575773,
    Int.negSucc 692005011, Int.negSucc 85796532, Int.negSucc 3148128, Int.negSucc 245128, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21114010107886, Int.negSucc 28208920976849, Int.ofNat 42216535456879, Int.negSucc 27922070911926, Int.ofNat 41565116846917, Int.negSucc 26474454814342, Int.ofNat 38493631832826, Int.negSucc 22329861344956,
    Int.ofNat 30471535168910, Int.negSucc 13983462103346, Int.ofNat 15462291224332, Int.negSucc 1411084102746, Int.negSucc 5702995818817, Int.ofNat 12117925095175, Int.negSucc 26742639286311, Int.ofNat 19724423995433,
    Int.negSucc 36201125996006, Int.ofNat 14891779730322, Int.negSucc 24380620926220, Int.negSucc 474381823129, Int.ofNat 4462778280262, Int.negSucc 12321327754388, Int.ofNat 27246233023013, Int.negSucc 7013819925712,
    Int.ofNat 20242439895279, Int.ofNat 6897982252359, Int.negSucc 8727606435503, Int.ofNat 4854479003196, Int.negSucc 20453698098233, Int.negSucc 8445777846196, Int.negSucc 171253015263, Int.ofNat 693710878885,
    Int.ofNat 13709357858476, Int.ofNat 10179809941831, Int.ofNat 290748550895, Int.negSucc 11726227606794, Int.negSucc 9467313392721, Int.ofNat 5218265601379, Int.ofNat 6208036780276, Int.negSucc 275167611142,
    Int.negSucc 1784259404219, Int.negSucc 565777555783, Int.ofNat 218630947230, Int.ofNat 164705174854, Int.ofNat 10869867645, Int.negSucc 7100740037, Int.negSucc 5982956902, Int.negSucc 864929912,
    Int.negSucc 110173625, Int.negSucc 4120075, Int.negSucc 328988, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 3146017569686, Int.ofNat 11752719453243, Int.negSucc 5272310181054, Int.ofNat 8266182246499, Int.negSucc 2208513107007, Int.ofNat 1185070348177, Int.ofNat 2749602121162, Int.negSucc 9206450531571,
    Int.ofNat 8850842566098, Int.negSucc 21313480047107, Int.ofNat 14238171847220, Int.negSucc 31325563104143, Int.ofNat 15979696428273, Int.negSucc 33427363579591, Int.ofNat 11492005939130, Int.negSucc 22621868692439,
    Int.ofNat 1490647956449, Int.negSucc 290201104290, Int.negSucc 7876737272278, Int.ofNat 21601740559573, Int.negSucc 8435696166153, Int.ofNat 25683516551748, Int.ofNat 164111378869, Int.ofNat 6436142328522,
    Int.ofNat 5763172905134, Int.negSucc 16510641703034, Int.negSucc 656677651470, Int.negSucc 15547384676383, Int.negSucc 5487330432617, Int.ofNat 5518755628734, Int.ofNat 4360670478093, Int.ofNat 12246501536486,
    Int.ofNat 4638799323185, Int.negSucc 2725255971550, Int.negSucc 8936534109696, Int.negSucc 7533618420718, Int.ofNat 4667464110110, Int.ofNat 5832485171454, Int.negSucc 217410955027, Int.negSucc 1788905585555,
    Int.negSucc 614241849226, Int.ofNat 223215713528, Int.ofNat 181376250979, Int.ofNat 14009377252, Int.negSucc 7535542808, Int.negSucc 6953949177, Int.negSucc 1032327378, Int.negSucc 135099821,
    Int.negSucc 5150007, Int.negSucc 421779, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13047590216577, Int.ofNat 11585765604606, Int.negSucc 26874031417048, Int.ofNat 12130934243563, Int.negSucc 28826425906608, Int.ofNat 12802724206253, Int.negSucc 30739499876726, Int.ofNat 12772387412947,
    Int.negSucc 30523534438250, Int.ofNat 10969404232410, Int.negSucc 25568126371671, Int.ofNat 6636228123709, Int.negSucc 14015554010193, Int.ofNat 302093970340, Int.ofNat 2955007098451, Int.negSucc 5460111233707,
    Int.ofNat 19133166705541, Int.negSucc 6950832368788, Int.ofNat 24684632091215, Int.negSucc 2832299861692, Int.ofNat 13509735176832, Int.ofNat 2522822980767, Int.negSucc 7258556407773, Int.ofNat 2294223671595,
    Int.negSucc 18251962729256, Int.negSucc 2420965921404, Int.negSucc 7628152198779, Int.negSucc 1438292118777, Int.ofNat 9649909048704, Int.ofNat 4757870585991, Int.ofNat 8801070792701, Int.ofNat 465927253548,
    Int.negSucc 5021221490356, Int.negSucc 6028547400227, Int.negSucc 5037116030094, Int.ofNat 4005389194979, Int.ofNat 5035858899575, Int.negSucc 231756331304, Int.negSucc 1688027040067, Int.negSucc 614114526227,
    Int.ofNat 219072523966, Int.ofNat 189535307104, Int.ofNat 16126122900, Int.negSucc 7711654132, Int.negSucc 7727608431, Int.negSucc 1176781831, Int.negSucc 158231230, Int.negSucc 6149765,
    Int.negSucc 516680, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3808612564424, Int.negSucc 20984435077360, Int.ofNat 7279322579445, Int.negSucc 19290983800203, Int.ofNat 6195983246139, Int.negSucc 15488631241678, Int.ofNat 4225490559199, Int.negSucc 9020281322549,
    Int.ofNat 1358481587204, Int.ofNat 203984812696, Int.negSucc 1977874135757, Int.ofNat 10911442655142, Int.negSucc 4708066462352, Int.ofNat 19753362736514, Int.negSucc 5391234586422, Int.ofNat 21857982681584,
    Int.negSucc 3323347978574, Int.ofNat 13777912305283, Int.ofNat 100459165215, Int.negSucc 1890081784245, Int.ofNat 1722568091183, Int.negSucc 14726146197576, Int.ofNat 112138732791, Int.negSucc 13452756311305,
    Int.negSucc 1282530309360, Int.ofNat 641341293626, Int.ofNat 1276149794486, Int.ofNat 10644761035577, Int.ofNat 3045430474009, Int.ofNat 4329618533292, Int.negSucc 1874304315213, Int.negSucc 5902787448816,
    Int.negSucc 3401448773982, Int.negSucc 2580703918930, Int.ofNat 3270718750148, Int.ofNat 3981075566611, Int.negSucc 299099071330, Int.negSucc 1498934436546, Int.negSucc 565907232318, Int.ofNat 207009965828,
    Int.ofNat 188076814193, Int.ofNat 16813998524, Int.negSucc 7628912470, Int.negSucc 8211390821, Int.negSucc 1281364324, Int.negSucc 177035290, Int.negSucc 7016710, Int.negSucc 604893,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3507986927572, Int.negSucc 1360928844940, Int.ofNat 7886911060471, Int.negSucc 1871690014565, Int.ofNat 10362267371292, Int.negSucc 2774403072519, Int.ofNat 13938874150287, Int.negSucc 3791320118464,
    Int.ofNat 17534341114909, Int.negSucc 4464391007866, Int.ofNat 19357283899020, Int.negSucc 4263993597795, Int.ofNat 17241975327448, Int.negSucc 2921231191091, Int.ofNat 9838994015158, Int.negSucc 870262046324,
    Int.negSucc 1494829333447, Int.ofNat 703543786926, Int.negSucc 11569366877715, Int.ofNat 804512336930, Int.negSucc 13535821884247, Int.ofNat 76289263661, Int.negSucc 5133320455205, Int.ofNat 456730064819,
    Int.ofNat 6187016039072, Int.ofNat 1826077709313, Int.ofNat 8494943470991, Int.ofNat 784433247739, Int.ofNat 270554591809, Int.negSucc 2518582876384, Int.negSucc 5352994098271, Int.negSucc 1338296762741,
    Int.negSucc 635016967121, Int.ofNat 2501670909216, Int.ofNat 2858983512605, Int.negSucc 383109624831, Int.negSucc 1251084896404, Int.negSucc 479476953255, Int.ofNat 188397697888, Int.ofNat 177285218834,
    Int.ofNat 15943029027, Int.negSucc 7311814213, Int.negSucc 8344194397, Int.negSucc 1332855430, Int.negSucc 189237371, Int.negSucc 7650486, Int.negSucc 676904, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2002175922315, Int.ofNat 16429491880905, Int.negSucc 4002614448084, Int.ofNat 16211228794800, Int.negSucc 3948439944381, Int.ofNat 15404595659338, Int.negSucc 3709884024024, Int.ofNat 13351023150517,
    Int.negSucc 3126919914525, Int.ofNat 9350990926242, Int.negSucc 2120958648115, Int.ofNat 3174258691237, Int.negSucc 832240030725, Int.negSucc 4234163704184, Int.ofNat 334211362416, Int.negSucc 10325524933588,
    Int.ofNat 927433762582, Int.negSucc 11694320265279, Int.ofNat 913061385787, Int.negSucc 6580449473536, Int.ofNat 852102343742, Int.ofNat 2181457004473, Int.ofNat 1120920079682, Int.ofNat 7554884035470,
    Int.ofNat 866378345639, Int.ofNat 4652485313394, Int.negSucc 835105371027, Int.negSucc 2293986657737, Int.negSucc 2012841928207, Int.negSucc 3881695891287, Int.ofNat 26558700220, Int.ofNat 578148533958,
    Int.ofNat 1748721774392, Int.ofNat 1837407759424, Int.negSucc 445892104047, Int.negSucc 979155347208, Int.negSucc 371060069244, Int.ofNat 164951038061, Int.ofNat 158753715760, Int.ofNat 13695874026,
    Int.negSucc 6801293706, Int.negSucc 8108944155, Int.negSucc 1324470809, Int.negSucc 193268986, Int.negSucc 7971876, Int.negSucc 724130, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2027479543502, Int.negSucc 2117310334923, Int.ofNat 3531944088521, Int.negSucc 1906296702538, Int.ofNat 1953580679344, Int.negSucc 1477129746766, Int.negSucc 645964404254, Int.negSucc 842196385590,
    Int.negSucc 4014060814266, Int.negSucc 74524463508, Int.negSucc 7453257523849, Int.ofNat 668588345792, Int.negSucc 9715766663547, Int.ofNat 1186687370774, Int.negSucc 9312919879608, Int.ofNat 1358207393248,
    Int.negSucc 5464107632699, Int.ofNat 1247697897780, Int.ofNat 638301164412, Int.ofNat 1003602806941, Int.ofNat 5519664984851, Int.ofNat 549726925283, Int.ofNat 5575295018062, Int.negSucc 377007902488,
    Int.ofNat 992468158044, Int.negSucc 1370418914830, Int.negSucc 3099197751458, Int.negSucc 1033207132972, Int.negSucc 2177372746077, Int.ofNat 712868903225, Int.ofNat 1088310083264, Int.ofNat 1072779443064,
    Int.ofNat 1025603339760, Int.negSucc 462186356449, Int.negSucc 715762169331, Int.negSucc 258748185645, Int.ofNat 138580533268, Int.ofNat 135012958230, Int.ofNat 10513824708, Int.negSucc 6146112906,
    Int.negSucc 7536168227, Int.negSucc 1257319179, Int.negSucc 188596737, Int.negSucc 7938961, Int.negSucc 740588, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 218860431017, Int.negSucc 6798108507816, Int.ofNat 513009717454, Int.negSucc 7179235571548, Int.ofNat 724360532721, Int.negSucc 7756911520458, Int.ofNat 1025507319660, Int.negSucc 8150240318367,
    Int.ofNat 1335422361140, Int.negSucc 7810732749799, Int.ofNat 1547953087021, Int.negSucc 6182006877655, Int.ofNat 1564701305770, Int.negSucc 3058362114798, Int.ofNat 1340510126428, Int.ofNat 949600731166,
    Int.ofNat 900359808443, Int.ofNat 4237572239452, Int.ofNat 298063891789, Int.ofNat 4900538842364, Int.negSucc 409200125449, Int.ofNat 2380311922523, Int.negSucc 1022806291069, Int.negSucc 1252914089599,
    Int.negSucc 1043242590707, Int.negSucc 2606235328613, Int.negSucc 132754640624, Int.negSucc 781484118182, Int.ofNat 865371146196, Int.ofNat 1090839817798, Int.ofNat 529561022625, Int.ofNat 462830456803,
    Int.negSucc 426282285070, Int.negSucc 485741344337, Int.negSucc 158030472942, Int.ofNat 111270122639, Int.ofNat 108985256220, Int.ofNat 6972590398, Int.negSucc 5396340685, Int.negSucc 6697539928,
    Int.negSucc 1140163211, Int.negSucc 175837405, Int.negSucc 7556034, Int.negSucc 724130, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2726664149471, Int.ofNat 1636206325316, Int.negSucc 5297866162259, Int.ofNat 1646000435039, Int.negSucc 4786075683962, Int.ofNat 1639160494590, Int.negSucc 3806253349592, Int.ofNat 1569033498868,
    Int.negSucc 2259600553152, Int.ofNat 1383231311952, Int.negSucc 197461298979, Int.ofNat 1046377926912, Int.ofNat 2021263746077, Int.ofNat 563829863250, Int.ofNat 3675148124179, Int.negSucc 6206676922,
    Int.ofNat 3917481514494, Int.negSucc 554895842823, Int.ofNat 2387701232848, Int.negSucc 922722388478, Int.negSucc 140092747228, Int.negSucc 905878865286, Int.negSucc 1896340201720, Int.negSucc 378117948017,
    Int.negSucc 1569418521305, Int.ofNat 398687072607, Int.ofNat 67706337061, Int.ofNat 694001891077, Int.ofNat 831077414653, Int.ofNat 150918321145, Int.ofNat 129295220400, Int.negSucc 350087388680,
    Int.negSucc 303185408034, Int.negSucc 78802320263, Int.ofNat 84929683776, Int.ofNat 83421149794, Int.ofNat 3632605450, Int.negSucc 4599681437, Int.negSucc 5691257144, Int.negSucc 987554024,
    Int.negSucc 156625158, Int.negSucc 6872688, Int.negSucc 676904, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 520524701414, Int.ofNat 298555886690, Int.ofNat 1002519667606, Int.ofNat 627377172608, Int.ofNat 883083185410, Int.ofNat 1243413730592, Int.ofNat 674814314900, Int.ofNat 2036459953700,
    Int.ofNat 375879051722, Int.ofNat 2792241126398, Int.ofNat 4527038610, Int.ofNat 3190428269084, Int.negSucc 388853497792, Int.ofNat 2895099014148, Int.negSucc 719231153066, Int.ofNat 1769030696393,
    Int.negSucc 879876969392, Int.ofNat 126473640737, Int.negSucc 774790457784, Int.negSucc 1234240794818, Int.negSucc 379528507348, Int.negSucc 1493232537789, Int.ofNat 168708632502, Int.negSucc 609516775539,
    Int.ofNat 534776806741, Int.ofNat 406816722162, Int.ofNat 403761107621, Int.ofNat 511953973743, Int.negSucc 64987380162, Int.negSucc 29864803049, Int.negSucc 255047291723, Int.negSucc 171464615038,
    Int.negSucc 24495030005, Int.ofNat 61203587740, Int.ofNat 60461279146, Int.ofNat 913588704, Int.negSucc 3799839570, Int.negSucc 4623344672, Int.negSucc 816883804, Int.negSucc 133270048,
    Int.negSucc 5973337, Int.negSucc 604893, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1237610121459, Int.negSucc 197156807663, Int.ofNat 2494009916197, Int.negSucc 263954184443, Int.ofNat 2522990183500, Int.negSucc 387834211252, Int.ofNat 2483343510010, Int.negSucc 546495238837,
    Int.ofNat 2260739864273, Int.negSucc 701725114308, Int.ofNat 1747556177406, Int.negSucc 800083966295, Int.ofNat 919123181279, Int.negSucc 782694628445, Int.negSucc 79326911892, Int.negSucc 607257245180,
    Int.negSucc 910094042580, Int.negSucc 280306296277, Int.negSucc 1183612664376, Int.ofNat 111494748062, Int.negSucc 765554032266, Int.ofNat 399867354363, Int.negSucc 16079009628, Int.ofNat 412212469955,
    Int.ofNat 416452595251, Int.ofNat 141153990954, Int.ofNat 251813934087, Int.negSucc 149569768708, Int.negSucc 78955640405, Int.negSucc 162684527047, Int.negSucc 85584913231, Int.ofNat 6883551425,
    Int.ofNat 41272808253, Int.ofNat 41408910440, Int.negSucc 971783903, Int.negSucc 3035471132, Int.negSucc 3589742429, Int.negSucc 645174658, Int.negSucc 108305669, Int.negSucc 4960207,
    Int.negSucc 516680, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 364376497770, Int.ofNat 1260505128108, Int.negSucc 731990611287, Int.ofNat 1149164692739, Int.negSucc 736053460841, Int.ofNat 916214318744, Int.negSucc 724762360229, Int.ofNat 554825883381,
    Int.negSucc 674433697798, Int.ofNat 86894334921, Int.negSucc 560805127085, Int.negSucc 409522112009, Int.negSucc 370963607120, Int.negSucc 793011452348, Int.negSucc 118566243512, Int.negSucc 902499395459,
    Int.ofNat 144408952014, Int.negSucc 662049143703, Int.ofNat 331883091988, Int.negSucc 190550390517, Int.ofNat 358233697461, Int.ofNat 212492514223, Int.ofNat 204442740654, Int.ofNat 288491260103,
    Int.negSucc 25479708069, Int.ofNat 88762967144, Int.negSucc 149374841665, Int.negSucc 72980205378, Int.negSucc 87855054610, Int.negSucc 35719868123, Int.ofNat 20606600580, Int.ofNat 25720650500,
    Int.ofNat 26724049996, Int.negSucc 2016221073, Int.negSucc 2338695328, Int.negSucc 2663233397, Int.negSucc 486409608, Int.negSucc 84047153, Int.negSucc 3934492, Int.negSucc 421779,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88993352317, Int.negSucc 422320134810, Int.negSucc 213797949538, Int.negSucc 391125870132, Int.negSucc 314550760379, Int.negSucc 326073638665, Int.negSucc 458169736126, Int.negSucc 224605913003,
    Int.negSucc 603390260462, Int.negSucc 89462752083, Int.negSucc 690958025784, Int.ofNat 65060387902, Int.negSucc 659039054433, Int.ofNat 209005151261, Int.negSucc 477341157299, Int.ofNat 299933693265,
    Int.negSucc 187091939806, Int.ofNat 298351034777, Int.ofNat 90429704783, Int.ofNat 194683039572, Int.ofNat 216537425136, Int.ofNat 33735744706, Int.ofNat 151300590782, Int.negSucc 92948950501,
    Int.ofNat 10169529519, Int.negSucc 109644555996, Int.negSucc 49036357487, Int.negSucc 36466346469, Int.negSucc 10703365965, Int.ofNat 22940859373, Int.ofNat 14519001680, Int.ofNat 16187335934,
    Int.negSucc 2363872300, Int.negSucc 1733112113, Int.negSucc 1887337192, Int.negSucc 349947245, Int.negSucc 62263247, Int.negSucc 2980408, Int.negSucc 328988, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23480641985, Int.negSucc 535159451310, Int.ofNat 59027469522, Int.negSucc 536405552188, Int.ofNat 93524410686, Int.negSucc 528530815623, Int.ofNat 144798952844, Int.negSucc 493543843359,
    Int.ofNat 202046238600, Int.negSucc 412670675279, Int.ofNat 248788814068, Int.negSucc 278119103611, Int.ofNat 265044463430, Int.negSucc 106575734537, Int.ofNat 233974785592, Int.ofNat 55559258792,
    Int.ofNat 152642105157, Int.ofNat 148549900381, Int.ofNat 41879787021, Int.ofNat 139355061474, Int.negSucc 54865609978, Int.ofNat 58239730072, Int.negSucc 93103478059, Int.negSucc 15261022618,
    Int.negSucc 63149052370, Int.negSucc 26421192727, Int.negSucc 6991802328, Int.negSucc 610104473, Int.ofNat 19425929141, Int.ofNat 7143856557, Int.ofNat 9149425459, Int.negSucc 2233276769,
    Int.negSucc 1232082125, Int.negSucc 1277068077, Int.negSucc 240172356, Int.negSucc 44018843, Int.negSucc 2155417, Int.negSucc 245128, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 134090120477, Int.ofNat 222290033637, Int.negSucc 257981086668, Int.ofNat 224676821347, Int.negSucc 226635479070, Int.ofNat 225991885096, Int.negSucc 173115080361, Int.ofNat 219918089205,
    Int.negSucc 99440702580, Int.ofNat 198876506313, Int.negSucc 14812937165, Int.ofNat 157066287114, Int.ofNat 62372602419, Int.ofNat 94738812782, Int.ofNat 108659366929, Int.ofNat 21996959781,
    Int.ofNat 107760599539, Int.negSucc 41325693525, Int.ofNat 65392664066, Int.negSucc 73228729437, Int.ofNat 12312867195, Int.negSucc 63842362857, Int.negSucc 16142947460, Int.negSucc 26977906979,
    Int.negSucc 11589013285, Int.ofNat 6181199948, Int.ofNat 1922839861, Int.ofNat 14007602405, Int.ofNat 2777086953, Int.ofNat 4782779076, Int.negSucc 1845964473, Int.negSucc 838207796,
    Int.negSucc 824719606, Int.negSucc 157175014, Int.negSucc 29688024, Int.negSucc 1487655, Int.negSucc 174418, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 69883241002, Int.negSucc 13639825205, Int.ofNat 135878302467, Int.negSucc 1539307116, Int.ofNat 123765381192, Int.ofNat 20424296681, Int.ofNat 102469398289, Int.ofNat 47364722110,
    Int.ofNat 71632442711, Int.ofNat 71631253132, Int.ofNat 33081557281, Int.ofNat 84152929450, Int.negSucc 7781509353, Int.ofNat 78069966548, Int.negSucc 41966838790, Int.ofNat 53729316186,
    Int.negSucc 59516719036, Int.ofNat 21359173363, Int.negSucc 54844323567, Int.negSucc 3276552571, Int.negSucc 32141957345, Int.negSucc 10217651105, Int.negSucc 5562565718, Int.negSucc 4119537634,
    Int.ofNat 9502119539, Int.ofNat 1499444207, Int.ofNat 8933278540, Int.ofNat 524600280, Int.ofNat 2278031678, Int.negSucc 1378975727, Int.negSucc 544511412, Int.negSucc 508044779,
    Int.negSucc 98034397, Int.negSucc 19092945, Int.negSucc 979516, Int.negSucc 118472, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21051640211, Int.ofNat 36260705667, Int.ofNat 44928662322, Int.ofNat 27254939210, Int.ofNat 52343278175, Int.ofNat 10383166620, Int.ofNat 61317385253, Int.negSucc 11811348809,
    Int.ofNat 67471041783, Int.negSucc 35138896088, Int.ofNat 66452180519, Int.negSucc 54040310315, Int.ofNat 56052766112, Int.negSucc 62873602310, Int.ofNat 38177277103, Int.negSucc 58250849824,
    Int.ofNat 18904683736, Int.negSucc 41516024047, Int.ofNat 5309012180, Int.negSucc 19462839471, Int.ofNat 416030677, Int.negSucc 1507788487, Int.ofNat 938480512, Int.ofNat 6103369192,
    Int.ofNat 1289581896, Int.ofNat 4695568165, Int.negSucc 115432079, Int.ofNat 993432761, Int.negSucc 872289942, Int.negSucc 323225311, Int.negSucc 294768919, Int.negSucc 58068939,
    Int.negSucc 11675125, Int.negSucc 614974, Int.negSucc 76788, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_2_r3_e0_M : List (List Int) := c2_LHB_2_r3_e0_p0 ++ c2_LHB_2_r3_e0_p1 ++ c2_LHB_2_r3_e0_p2 ++ c2_LHB_2_r3_e0_p3 ++ c2_LHB_2_r3_e0_p4 ++ c2_LHB_2_r3_e0_p5 ++ c2_LHB_2_r3_e0_p6
private def c2_LHB_2_r3_e0 : List (List Int) × Nat := (c2_LHB_2_r3_e0_M, 8151454939623293)
private def c2_LHB_2_r3 : List (List (List Int) × Nat) := [c2_LHB_2_r3_e0]

private def c2_LHB_2_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x552b4d426c632cdd8a6 0x651e810793e395487686f true 0x7f22e28d65179cc7af7d5777a9c49af3ed7fa6e8b3942e5f85069fff45f51ec8f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4bdbe5c74233fd94941aab2015dafa164edb86c2ef4cea1591fa846dae489cd60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbeb0cc2d688dc952794ce8012c3330943a2ddb0a633d7259111de3772ea7125e1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f43499481bd6411aa69e835dc056e9b9f53f137aeb95a6eaded360d271816de8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050122f429a9a2575993293b6ab33d691dcb60c11772adc8aa3043b152e8d6780a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3e80384039fa456ced46cb536912dee66bb286afb0b06630e4de3487b27a9beec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c69c1aeeeaeea8019d34aa09bd546b4e739638d4bfac6768fa76cd0aee28f4bc500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149e3d225c0f654684d379d4e00b06f2491864fc4f2245ed469c636db30068e132000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cccbda31aa9d7a8eb0a7781b4950f29f85b186d35673767f9bfb43d3f3e349874000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001547f193ef9ab0b15f1f9c83451241851501e1e9b0f9302471845b938c2d9f9cb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d7197393538aecf808a6c7876d442c37b00009944a991e337412095c6bfa098cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0beed8c707f7a792ba531901fa6f62692c5c84528bbd216c568eade7b98fa62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242b98e1f6d26c1c9f9a8b391fb0936062480fb873a7438605e99c61ef0d951a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005308e005ec4a41f02443d2ee71c559d0c4d70be4ccc58d55c2e0c978c1bc204400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a49cd91500a96152fa8ae871a4da1ee5fa76cff2cff002fde9ed6282e4a24c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b7ea308be05850cd9c8eefab7bfa2e4d2873ab998b113576daf8b27b49c64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d850955962ac3e7b20a155dacfb72fc9efcfcc12d98b826be33fd1690e89c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047403de199b6c947cdb98507a9e9f02bc394fae985809a02af8d5cc9a56ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042d26f207a7e48b3d6f0ce187c679aad95a264348635d6b4628883dc75aa080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4dfe4f757c58baf503e841c1ff6f675176c6c4f95d0080205ca20153fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000725d6de7b7d5ed24a2b8390038818292e7f16b5ffc88fa73c75fca158fa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fa22db88d9ce88188c9d5485d72082d150a31c0fadb26a3a04bdcbb170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000967a5817ccba663bc3952e74eaa61f7cfc96e53fb3d9e1ef334d406de60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180574c58c958ff19ca7783e4e845dc44c798fd56eccbc02fbfd0e0bdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a1f4be9c17bc022759457a18377e21b631fde25b895bc7e312d9508e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018dd72fb7e184a6851eaac57a867e182a2d3e18e2b1731afebd25fd4a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bffe219f96338bd32b0862f689498a1e6d386b0dc78aa1a2de585c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141796345a75058d2236558dcf220a46fa8e48e9c58a873e5371930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004edce9687ed13370335949c2adf1fbd4c5460c02ab07619ef8219e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbb1e12b5eb71f2cbe4c999c87ae5ef161cc9e7d238c9fce7fe3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027cd0b877942ecdfd63b8b76d7e8633ed5ede97fd5333c3df4d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000655ea187e6759b9e0201f162c2584438ced8b9844e5e69c9c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff6ddb1d7605744a872d10eaf58f7f0a5511eada203c78f3ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027933135c956e5bc8adf1f57ef6a4c5e194ba67341648dcfb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515c754918930f9e12faa387eab75be82729b38bdcd2bf1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c127f86481305e26dbecf5a9a0046c9437efc49c1ef1bc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001482e17a8616044c09c332a12a0ac8bfe5c0d40305fa63e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002db86a9837daa431ecc21f62f58a7775adbd60485e65b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041109da766209c849b9f236c2f98f458556b797ad15b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084fdc3d1a2ff332eaedbc99f7061836be22b58659b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0b27409b3b5f7d2d89f17f32904345dc0ea30ca5d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012506bcff809782e51fe26ff06becc2034d7f2077c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013099a6d6a8d69a61ed3dfe491aa887e4f076659000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e073b855cfe9ba50f9731dd4d3876ed87a1c4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2bc0549cdf732fc8071618b62db760bc7112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023e03fbd730786a3fbb571453153a1da6ecd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8cf03d4d4b0feb6e7058b3d18273d3e4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e9a3fa6fd3f9efd16b2712907e06a9c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a9d4bc2f7c6bc25631d68aeff00ab7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001283d61cef718589c7b293970f37282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bda5bfe8eee5d2ae641fc353a7d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082d491c2eacb01fddc1deb191464000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a04a0ccbd794daeff33954e14400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029eeaf89a373184b9339a35ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db5444eb66f5c2196df5ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a38d0c933d165e009bf7 0x3f917146b28bce63d7beabbbd4e24d79f6bfd37459ca172fc2834fffa2fa8f64798000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c49ac51791c4712c70e3d301b738b70cbde190c899c3ed6a3cf622a6b8642004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029339a0327df5b1ac976d79aed89323758d1aa3d30b721fdc52f2f1c357c79624ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053121889ea39319a21e0d1e6ae21744028251c26c8a4ed7d00beeb49676c4d400c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b3bc876a3dadfe1640ed5ca0b5085d79b077c0e87f66e251088763cae49d86879c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010013dd2e0e23fdace74e6f170e00533caf409c7c7c84dce60f86f81ca877889fe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a859092e42154ad5dce937a9ebb2923045161d24b96893fd5811499d43a2adfd1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168504b3c38c7d23528f5454488f2b58bc6577f6d8364b78437ff3b63b06dbb730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008058570866f964a6ed832b129dc3bafe999e4ed86bffd48eeb7db104677022f8520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ab6e66ad8bc1964768e55ae5339b918ee3dae18019bfa67da2093b1ccc418860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d1a5baed3cfb470144f08e5d5cedc332622dfe5aeb6846b333ed34039c7382d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a649b34eaad82bf323a29d2f5cf345be07f02766c64313bf0ed79644c789c740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001382b79606c27cffe383fe5e2820d54d0e2cef1d031a7870ca300b0efc9b6c00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d61eed5f876acbb1171acf728b0f137897e3ba6556882468e467fd303f579a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004632d6a597b5fb647d6f3bc92a6e98dc4e7ead0fc6f094034a5899afa9802e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a77044b8d98ae0c3ba8f29b06ac0caa5734ad0e9eec34bb126743e37d6a270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8339308003400bb90eacece7ff3f442cef254820d1021e34559b0e1fea9300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1a949bad524516ee596d75519a2b0f73c61478c4d0172c00e1e3ac2a6050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169b255002d29467eb234a735333721ea04cace136ce4d491f43a8d49dcec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038562f5a7347149bee3b99e41abdfbf62c515743c8db30be9c6735c6421c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021dcd8d52a8b12d9b71dd7b09630a04998efd5fa1d502445e6c9ba58feb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055def0086ab99add09723982b36346000f731606ced401f4f6272c130c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002742164536f6e38e3633b39ae25dc7fe98fee16d36b96d7493dcc7db100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064df430d70dc424032c9b1c938cab5cbb198900dbaa9dd9ad23c1813a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000239a7161a9a9909867fa5feb03ed35f8b377d80a03eb194c9f11807220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c2f5206e47dbc2d9b1ef89b339ef6270fa0df55d10ab28de47e8ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001973b3025757c4d49d51563aaa4530e4a3d396c66eb75e7e8bf07c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041eff4e808b665bf6f8cce856cabda6cbf928d8ef7f5a628dbd382000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6a383dee2ff469415552dea968cb79ee4b90f60a518aa64a95480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002506873901cce7fceeedf31e8cb51be656f32e7b519e9f04b76e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067c3c22803367dd3d85221ff40d83ce05b496bdd2f28281e90c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010534443c0c0469b2362e11698b900a0f6ea3bb8577f9ddea770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002519513f20ce1ab513576a8051900dae0f7301fae64843226c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a33a6086fcb10d50592492e7ce33431e5425ae492c36c23800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a84e70a953b32fc64d72f9e409b013ef5eb9fb1e49c495c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184395d56d06f502c2a4b4c0874bb0ae385a5ef6a0f95be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025aa5b99ca7b5ea2fdbd167a26b2ec2c4079ad56a89eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050a79cb274cb9320fbe2b70ac27d45e26b23c2f579fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069960abe91f8ff0145eb10c08b677628820036acb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc9737764d82c66d6866e6f0671f3066bade467495000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4eebc59b39ad238adc76a9d1fc41f7cc97024034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185d28aaa47e1d04e28381ba6311d92d7027ffa6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001798c5c16319c4fe0a4ee7247535681a46671840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002231a44ad60cfacfd1eb537de6f6f4f1c1b7e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cfae12c7e4ee340a53517bdafc514ff018980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022980be209b589c77d41c0ddae47252eea1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019ebd7b5286bb1d2ffb80c01f28e02c9d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d40cb656fb1ab06dbbfec5885b9612400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ad5b004ea4366213093e66123a85c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc2000561b2de5f5197c3423e241f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c64e56f2cbb0f6e4c44ad68630c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dfc5781af1fed402ab327aef74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000257adfff02977c39ef4381cc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011eacb6d89e68f905b582f080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840ce1b02edf6e2896fe5 0x9046e8caeeb9584940a2d1c8019c8682496f745e14f609bb87857d1469ea2dd646d31276888455bccd261e99ed0be67db59f38c9a7 0x42adf416b502a09f0bbdff46589ee7ac60847c4eed930494358bd82322d0b29173011a9d1ba91cc7bd92676411a86f84b653b7de4d,
  BSMonomPM.mk 56 0x3e58ef58b4e5210bc62 0x5bb598502d9b4871578e2 true 0xe44692036721e82fb0cd62b3671fc0528f2ae9938ab880fda0c41a75ef64d312c7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c739cdafe3c6e4fe48f32fc8e30f87205ffa5fa448f13d84ab567c21d5468a2b96c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0c1e43701f0bf785f1503d2cde2dce32d7a821fbce2575fdb7e8f8452c83131000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091a616e1a43a2656f095fe5f21f9d1aafb321b506e706a5aa9bb037706a369dabc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075654102e1d11cc232cc2a9af44fd56679cfc09a872dc16e373dff56cc4c6b32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e7458ff67df71822aa55444aa02daf9d1b677be5996468a9d60a316d2b541aac2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000167590efffb3bca53db82ad89e9c02fd01bee9afc015475f69f65ebe3473c30ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001212c831a74122bae7883ed96ded30ca1e46d2377ecf86f94296195cc4c205001d08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f5a72cb48ad9fdebf6580902f4f47ddca204510ddd69d9092fb2f222969ee15600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad903bc18ef075dad5394e816e089fee628df8498992051396b9dc7cbe8c9b0a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018627a0dc255ad1c9e32ecedfb5822fca10ac57938a3d6b03fef40d934e9b59100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043ab27e216a45c2d4d13a29a207470a960ab585afc55d7c33d12ba1e7acf494dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd1a16fea23446fbb5437500427441cd25097273e3ba9258bb37696ee602b3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122b8a7d219cad71da286f68d8f7fbc5c75d5ccafde12421fda19c799f94759f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d529581d22fbf0363d06ac132e4931ee1596df31421a726bd9a143bed0234000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003802b62e950c04a2fbf83ed36c6132288e6859621eea67df5e7c01246c728700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df6a4ec43d72f0f5044def862076174fcd342755bb46cf052b356a12c64e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f9c59f6e882477279721c586b529173d998fd619157c2d042adcb130dd848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024f7e79867c2cd7ba5f8d977b19f7c6669063a92a365506a8d8ddb05f4da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dba343edb3855fc010265a4dfc9849344b0445932eb72489c03e4d257f5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048eb04eb6c407f3045a58b1c42ee1d3c7845e70344e1326cca8958d3740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001223cdc8d7224f9e5b70fb8b90a7baa03d1f84f5d04fe09c81f3e97f41d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d1f273d1176170219f1b09c257cf34c3f748ebda0d76dc097db207980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129f3433e66876b611d3d5ca6898ca2e481eab3a5979a3f99e272eeeca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d87bf33477606b29ceba51a377e50007bdf5d0f349e9a01178cc8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef93a5880f0ad66d988fd11abc903f45be3afa4d18083dc234069ad400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007002cc7220a1dcf7a5a9a6287dea9e1456eddb0c1e26f3425d48320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097ac19e11b6f09561d261bc10b72f18f4a0d65a7f8144743e6b0240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004df50992bcb42fd260dc368a1be1c726b5e53941ca8c6ac79c8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bc999b75beeba8d598e912ac2fe9edcbc058126883de6c10549000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6c3f1ddfe7eb63dce67540ddffecc885327736ff6805e9eb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001de2fd5ddb199b6c89ca71a161ddf8afbf75c7bcdf269f36c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120ac58bccb8f17c03f2d9ce3c1c654f5cd2c9cc4a3a20d3b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000946ea2e6f37770f2102dd5796dba859f11688e59c92f9a558000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f9ff212c51a150ac40cb83ec8d86b9dd151deee7a0dd140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002413d54c13219bdff7a8256b1a1655385441d88fc87d43800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001883d2af8a31638f64c49d9c4eacfa36ab5b3406b43578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cfb1d364aca858b5a5635180538047e1fd555c6f95500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d12ab2cd01244c71c4c4e5d723433f1a0b65e6a0ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fce208b628d386b8f83a7fd4e3eb5dcd03ce966170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b744607c39de3b8d2d9a02657dcde5bf2fb0ab6580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc468c5b3d7d84438654bef18c65bda3a4cb4ea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143f7dc4c4f8a5086124d2222d878cf74ab3386000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000244883d64fb9148ba2264aec7871f8cfd0bdf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0ff40df2b6fdd3beb6e6dd308b718f2a6c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002294dbe735746d082be7d46e6abd04fab38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e85aa4f8a8fe5676da7ef3e1e18189680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b0c3d14c4ffd3e0c82d097c708a0d920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6fcc4ad0fff0b5a3b1b2687a989cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbe83c1680fa0c6aa52eb630db7880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000707a35d9405ef58cb53e3ef8059c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000447ee37501852936fe5bc42d3780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fbf0f1eaabea94e2b888b37e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc6e9f51d7b7f5ee424ee5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007da01cbe5ea8af9aad89d 0x7280247a667e743ec81954cd7cebbae5ea31d3ed5173d1b7b059eb86ba0667b6a1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015d142fde341135b15016078ae8064209dd41febe374925d5adfddbd14b1625e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ab2635f9603e6b1bf6b0a7e40ee49584b125e7ef59dbc8972009247efcd061d0840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c53037376176ece1dbde19341a941cd445ac5873f770424a77b3e2bbf9b746d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0eb234a164694b16383ab79254894afbb5ee85797f4d141ef5ee6f8d72eb6f58a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6d71418520bd83a41303bbe230858be4662aab4ffc14013f0c8e89c32b3456f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013562030a5654a59ce2e73b79ad8ca3b2baaaee0bbf1c7924e82888e0dcf4b981fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd289c8b91f4b20fc295df949fdbc3588afeb626d7991b58f279e32d0dc0801d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed89d0b4360a13aabc32de9da130db18bcd90047b5461ed8817d5e83c8ca7a35de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d808ce931a97d9345a73a99ed48fb331e457934fa1d1dcb3d38267012838c1980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071e6fa4e3b611f0397c682e0bef87832108b77bd2c57580e763cce169b069ee80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011eb14c4f5c8233340d378cc36afe8de4e9792ec88b52757c1d689ee9bbcabd600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a1ebf645b7a45995199590bbc42f3bda646c494352d4f15d6c7bf1808fdfa380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070d8c0cb54a3822d6978db222e08a706d61aaad7ae198fc01a18f9808134d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084bd18ecf420cdb5c5cd79b3deb9bc1ee677cd025b44a6c138ba363f9345f380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e82cf7342af34cb51858df672169d166b24862dc9c38bd030eb040eb47a080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ea9da97372ad75c2e6caf215c84b867ab140ea120125594fffeae9e28e59c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e6aa191c297b255ef55275287ba28778b4856474fa11b5110bfdc052d5300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4c692d49b9c2cc1190f2ba3f5f3424667ce41a54406f2d42b25978fe7fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d730483245c1c07c7ce490bcc0305ee6e2a41d0c12e5207c89bba654ae200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000412fbdb76da11a30d9c90c5f1c37d5a1276c1878b3cbc8a5c7d148cff230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170ff34b8806d8cd221aa87282dd10e200052bd58ddce57f188b19072100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bd46d65519fb150320e68df0062063fe32245136234c3b2d709523318000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e37d5bed93b16eb76d31b440ea2e69a57a8d6c25b2def68ac3a8cf440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044d66e094ce821ea2afe855edd63be2cec25532981a8872d0ce6f9d7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e968995106792bc62a384293150ab4290a72f2d1b7f17c9ae5ea48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031174c7ff2f3ea5365b389b0da299b1b23e53cae7e8a003ba2a795a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001817cf59bf2d40ba0d67bd1f5b862f62178cca397f88e3a45bde88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9b5350f9f34552ebd5f86ba590569f0f63832e56005c047588f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed350b1b7d9921a73c74fff7747294b02141a31c3ca4d855d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c41b86ef749edad715ee59972678e7e0e859ed05f3cb6c8b7a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007224734f2f38ef925c347dd0efb35522ee46c41b89e75708dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a536e36bc96285a04ea82ba5f9cc27363be5e23e690b574400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ade460f9f6f082425d3cafdc2a2b4e7022e57e8af776c9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dee6dc45e1b62581e2ecc3f4b865bb95b661f9fbc2fb020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8143570e2c6d830010a41745f35612f250d9b38790560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c166a331770caa60323c553469fa6630f11d235f2788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf87059cdb4712edf564f50cda770fb604ace6aa3af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abb754e37b36b93fdc6d5e22e8a60d69c2614851fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b310cabaa83989b93ee4fbab1c63208a9d03e5eb50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b68f3d0147136b55d88b5f0096ee50ca8b3e63140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd2d10ce0c1932f27bbc8529c707bca6b057c948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020fa402899f80994f380d12447f572a58a9a5da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017ef40884969a826806591f51ee69572699e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e3ecd04004e05ca3cfe67e3152f7ba7ff48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a126333518359456b166387606b6aec1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd6b809358df04cb614947d47c2e3a8f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014128d89d4024dcfc41dc2d9d2ac843ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115686a0672f84204e87c7451469bb3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae3d499cdc7d05ce87a3bbfa03606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076353da9fe41d473db28fec7f9bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004119ec3839ed8fd41a9557a623c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f31def0e4799d0ff7638bcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6c39dd0300002687c9cc4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000862e8efa475595b9e7c97 0x1014dacba47a40d3a3f143c3577de595de8559a824becd0d0180d8c29aa609fe2c03b724ab9931047393d1497d33ea8210c6be75259 0x773af7176dd608fb6941c463b43e5199b43592c77e2788b23a5b7764b019f542a29b0c375fa45d071d5427328761f2365b0f82c563,
  BSMonomPM.mk 56 0x715cd9776314a5dfdbd 0x384ad01366db9e57aab07 true 0xab4a9ddd3230a396eab23170fc1257903bf3a3a37a57c63cb53ff52cfd002c9e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025db88d4b12ec56474025cd82edb986a42bb5d4eb04b5f588901efd4d3570f3146800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c99d2dd57c8628b183ae82e467478656646331e51d9c0bbef875f714c4529e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b568f42303cf77e906ea793b6465ab35a257ce6ac676084d5f93d7fd95f47ddcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c16da371d739f2ab32d28f4234a982a4f3aae8eebd0ddc355489380f7dcaeb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e7f65b1f3ba2f096ef17d1fe3f6aef4a35b6afd8e5000751f78bbd5645568c20f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001434229d2f2793d1c7cc2d30924db14db14ba7ea3bdf2e04572fa1fa632231b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b6ff72840b4f252c0f8c9fdc62260bd2def20eaea7c3fde424631dda6a84cace4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029a46fa72f11de317f9a665f86dad086b3562518a8d61e3e5e966e2d09320142000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba39f72b5d0d2e7fcf527934c246c7e449302f6682d8e7d9143b58056235b226000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bebf196b496f7f665dd541c79315d548aff5f0ab573c213af9d500a88636f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014502b6b9a70afc78d4070d7db8a8ec1968003ff93901a541ba6439e17099f951000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7375620c7e4ee9931190fd5213ebf0b5236749acd0abab814bccb33707b6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066572387983501475b461881e96fd5178f6ea51c0ce0ede2fce313f40a48f650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1a55605563118e513bbc8d58febc07fc21d7f3d0a8a6b3c2aaf6bafeb04e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ce42f73eec3f35f99fdea45ea4f639e32297c61bd4a772b836abff8201541000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031468c923521108af1ffc45344db115e302a092ff2992bbc8ec2ba6aa23e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b72fdb9399afe69dcbf79a495611087d98c8b9d9fcf0d972a4ec00b4c5090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c27fc8dcc0dd448f39f2bb793a5c1427292faa005aadf44925fc88acc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000740c2ebe02f434c7ecbe6595ee8e209e47d7c801c084f26d4bf9f531477a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016bbdd9a78f6bc8f7d1fa75d1b335c2e5ff41ff8bfaaa9e5e72b98036a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acaa109377459298a32274042ac0edc04c49858326c4e73b9a2e397e180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c01b792420d6307db28d8df07a5f218931764edcd75ca5fff657fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c65c3d6dee1268b089da297018e49559dc80b49cea51fae0c6ea1954480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034f7faba5df30977764cc8259e90f1982914732bf468d9f1bc16e326000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b18d6bd83c1dfb46df3a655f89b681ac88a9750e3b1f1c138fc5629c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000365bdd3941f430f532a90a3d2e1b4c48fa7da4fe555b2407d6012a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c8be9637d5f4554ddba19aa48f40bb7dfd718a41abcc3126b3b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b401022b7abd45c9a7d664ccabce6114265966f8a3260d04adcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a97674b2780a138aa449f547ec0d56f4dd5acf5e61f095c7cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac4448d3d68419f919cb2e369e4a2ca8dda195ddb6fc844f02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc0dc8eea686c16688395e6262a54f950c590bf4f41561bf080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce2edd4535d553c8348f428834a221568b5728e266773a9540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1bab281e7e24efc4ad74dc1ffcbf414450bc9a2c4b4c9d28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cfc7326b1203545b839c3e66a16035e194e789a50d72f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ad7f0ead9aa617f17f0ff5156c6e183f8b2bb65b9fe7ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162798cc3d245a013328994d240f8f8a51d9f5d2ffbc60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c677808a543850ee5af2faedcd25d509a35bf0a802400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dd94eda7ada13b266706679aca2c71bea7d9f586cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f8615370211bdbccb5276491700774daeb550dfd2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cddf908a33275075f37e28944e5e57d3eb75262e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295b2a392fb929f38756a6375ab88d5f163fac18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001922344e387f47513bfce056296726bb2b3f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003955ad3b0795a806f27cc499f8f0a82fe3c37e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002363b48f38056594412bbb42522b5e5803bd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000390fd35ede71e061e3fdeb26cc78c0e174c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d2bfee7ddb4f612a4ee5ac941bf0327400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278a024ed2dc05f15d46b01b9a9c8e07c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016fd456a7641f21b3f95d89c6b084780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012523b102293d59a0d841c3deb69ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097b55a06b1f8a3252e17afbc0d080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052730f7031e0a383d46eed78530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200202acbddfaffcdd9c1ca0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096219a8ae18da9f8effc89200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005119f3607426087c63777 0x76a895bc558fa5775a3e0dbb55a8606a745d4a090377685a025166611c03d4b43c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a048533ed1f9acb06cf7b604d6a16a2241bf35216cd3aefda0f927d3e8486144800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebab7e41cf363de2f9ec903410dedb3c3c7057adc38ee00e7d76e7a935361bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fdc46335bf5d43c513ecdacd1f7cc8a1c80f8fda9d3303faccd389864c071dd3c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1c66bce595858cd2c7ecddd636450bfd8d3ba084f28b2a9a0daca2209290178000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038ce470812599c81a58c9b7ba78663e5090c26e96352c4ee0a2dd927d149aa409200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff36d6365bd31eef39a40ea213da73b6af4a5ccc3777aea59e1fc9c3e096ae400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363131cce2f36d5c5b05cf1b2e009184449a151261444e1e5f5bc70f233b8e03d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dfd94e0e99a1552a435b5ebe6bcf1b3f7cb3bfedf230c848c671e242266e578000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f5f75ae9ce25f53a9c7ac9ba81bdfe8fdc0ab92bc57490a97ff8a41416ce60880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024d53a2aa1255ea93104ca4832c378189043c637fa895e61ec5a5a748bbab0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bee6fe75a5ceaf9151a3d8a25bc5aa5179b6ccc8733e05afb35ed9168b738ce800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125b9e3ac69ccfe55a6710fd192859d13bc8ac393f84e27bed0db3e8207f210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032547f3f295d5cc9c4308c6473d3e337f05e8edec9074f9619cdb1b43ceadd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061cc73b50483cb37f61256673f5ab945d0e0310531a26c52b9766022949c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098e8b7f07ba12080f7c4591284112ccb9cd4033e230927a8b0bc17e2b85b38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d3934bb47362a13a86fb5ceb022486286c6927f194cf702fa7841731c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001580bec0c933be04166ee08cebdb7e0c82cc9c5c48a6ea5384ab5ed379b4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd41c2204b214c353c290b13ed1225f57d26b48fb014cfafbccdf806b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002493ab6e1a32970684bb1ec494bef060ceec6e359810749fda8da31172d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c80684fea067c345675b7055a7fe58ded0a83b62b24340096ca11ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc17e304a2aa8744c86e68c8fa48de0205816023b9710dd6d70e5efe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdbdbf9800a46292bd21c8206523d78f55b0ad971657c71e07b0770d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003061f87a500de8357d3098ed3ea60e0b0c810800c01df2c451b8498e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dda6249a526ac09fb462d5a010309bc4fd90df0778f986add2fc0580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002651419873d6f8639c0cdb2530ef4359666e9e22db46549448cd4aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c829c8c812a5e53d188d02b6cae2120e28b1822b5cee358efa33b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d2e2c87fc75eefca742d187b3f0b599c98b7b84fe31ef7e88ccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c6dc2f8beeb41ec5caa7a9553e8437d7e8fbdfc493181ecc2e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba56434be415164c43af0eab67010fc2ee30bc947e6a8fbc5720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004caaaecc923b0cc2bc0666b44a365f25adff6647361d62619b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004787c55088a5b9c56e9140777e60d81e9412fd087e007bac8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020863015a39a95044132b66983a7d23a6cd3eafc61dff21400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157a2d28b22011d34bb29432812f326ffb040e619496d6da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aac08d0b24cd686c49e46d061802bda89687a9a2b328cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000502582be348fec95549837574e5b657fd7ab6a5407d6d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002afd64bf5cb96c98b82e5776e7006030c07b6d10753c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5f8824dff7113f601eb6e4a3492212311cbd58dc9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083506bb744bac3233018fdfa75e1406b2477875c05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f4619200b116f551b78caa8485b4f31fc5ea2732000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b3fe43536f6282a53dd0b301194c9d431a80778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032aac6ef58528ad71f9afea4b35bddc643370e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1fdc1bbabc59d2ae92e87dac9701356eb8dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb9884971befa5decc8f3817f30c67db31a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024cbb710907f0cf0db2b455aa3bf9b6798e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031cdf66e173d8e1908feb2904dde9a53e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd64ea28ee44b363fd1760073dadc87a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c66e1422d5fcf652dee1f9bfaa0af4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc613efe7a1e022a64f42bb72f7b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7846063c96dd5b4f1899039879c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d93bcfe8287a417318d950364c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e7e5e13f212956dc5f493f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ae710a18ed73617d2224a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d7dc532fe4473c69624f 0xd2448960da14a3d745dc01356dce53a1949a400de7ba71e2c187a4defc2bc4671dc98ac4045966fcbf2f3aaf6da3e3652a336cb39 0x7e6902b8dfcbc4c4212ef6e939fb6c1e92b8c786efd6a1010ced3cdb1828bf587e545263b5b75442cd992c6e435d768ea164986cf,
  BSMonomPM.mk 56 0xc2b5183177c88cd7198 0x2f544b6226c022a0fac6e true 0x28944f55645d1d4215c0783c8eac1ad8a41df408ad5f80f6b04be39b672db3183d68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050a31867457f605df299addcb38c1c4bec172271fe5035668d7794bcaed26831f2640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023683c26508e79a3fbc5f45a08bf38112666b4f4571359da16f406f4688b1ff5100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b4ba27739d4d824b912917f4ba2287b98a5b6a74e655dc96b95c1671c9140abd8700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176a46b89e3d2352fb9009982c5dd3110763abe655b98f4ab6314c5341d74525a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000325e426924f8b48891046df013e243a4fd2c18faea9e2d1a0dd8e7d989026bf2679000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000475e565f30e733d103da884d5d167b70666f7f7c98c37263611bcdc6bd40528e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032a69fadffb0eaa3ec7791401c2140c0375f375b3641459ee49e02bf3cda25c61940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006335c4e61b593e185ba1c54e487bd4bbe109957e8b255c4d1d4596180e63b6b8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e47da0ac41730850ed13349bb154be6b8866975ffdc8e484d72b97d0ebe52f922c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cd5fa4c174eeb9fc0cff6599715231667ba8d88d10247610022a3186077acc7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc1fecc8b4204af325eedccf6d380b54fc971a281e5396941834daeca2c4271f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025160b84e4e20121ee54e45085ad7ca6e5dfe626804065931a5f7fe7156a92fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000324dbf8da055c53058ded49e4f36def91b531b035d1afed8a8bb9fa6c10a1457800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfa092b6b6aa9558d609f11f07741ed10c4f2f49cd30ed616917bd0c3c986a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a66e094ff5273810ba7c3e20f044cf689892b45bf6db9112f5d2e9d91cedd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b748d118bb88d81970753777e7b369e40d2b6264fc3c407c2771df5116c9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e3df734e8efac213d636f9e7d5610f32c24bea6e7203e7925f4dbb8f339b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072940cb82807cf400c8e6698b7b5c41069e8ac9bd0f6bde9d6facbf78cec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258242eb4743e6f7b13dbbbd7701724f9cd61f405be0c3bc8b20c50dba94c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e114488e6f1c2aa4ecd28d508f19f72f09260ccbbb811995649e5a2bef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003157c8c093fe4418d60604ddf82ba40dd145f541863fcd68605f871cdbe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f75b1a4aa238702ceff8e676c427b4c1f5d5dd1b48a0abe90541b1d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326d18c55e01381acd1fe7eaf1f88c28c337a9fe1ff74b99d4348d9a20800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001805340e40b30b34dfc688c0cab73f6ca00bbbc9520a48beaf77181b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000285dd94e0324bca4a9ce578c2781a6e4cb1ff9df93d5a5b7965dbcbc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155843b14f637ef561e718fcebede86aa84b1b6001aea3dfd7119ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001972105f6d5e8ae79321866af6176eba086e6043718b4537e0c3f0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecaf32ed9c7795054b2020824b99b4688c49bdcfffb08b7cd2d4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca9d34c03f8c2a39ff80c41343ddb9e9d12ba2b4cffc0f29827a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000803c60d7e1eafdf3f7dd6fd317d785574d892ab7bdcf3b44c0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f9d1ce3f30d2e10cc6d5f98593da05d536592e332065a06f4500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036492b23edcf0aaa86a75c42327a7642bee83d81ed74e0b33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a3e47abd225692f34cfd7f3d3583125f67a26b6c82ac7570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e4803cc2241e55349ede83a2c1165fbd92bd62c8ed18a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fa1977379aa3b4b584d42aa5c892cc2525bb657aa71a96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048fb2f86dc3c54f3744d3a0033b0d9d35f12844cdbe8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120a3cbae3b4fea6093d1f3f7933728b8d05abae3a2810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3eef4753a865b6ce4e72b1e93ea04a99abda361f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029e1b49247e725afd48421b248675114130bd048549000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002197dad748076d99a5c85d94ebc1f9eb0bb491a1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b137b97f8e781ac3974b6acbc9c68d9229a5bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab348ed1d846e5b6109555f928e1685d931f5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006062075f4e66e122f239b29f6a5b9997561dbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a2ad16b6570c1426d06e0eec893b4f3f9f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b5e73d10a7e7f8091cca289e54f221609e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419f496f6d573548875a2d0bd16e0de9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cb2fead4167c2a960e95a9592064aed800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026e2621a38bdc5719d1a802da933a97000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001acd05585edd0e94e48dc9b0b93b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e47587f6600ced39667cd70b17e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ed73fd0da48438289820b1600c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b304408cdf8045ff9de07753000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5777c55ff3fe403b9dc7620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000466fa9664c1d4da43092a 0x145182eb57efb6641f129670cb08ca4f8f377c8bb2a5160781b89d34b8c66c953f920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004613c4d11365420f4a8e3bc3d8dee822add84040b19f351385651f1143ab265a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3527f0f29ca9c994f1560f4af0e92cfb73e703592b0cbeb73c0f55726b7eecb9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dc158b3bad3a545ea1a47ac32866bcd056860f8b46819cbc2e2cc99058e2d4a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000279f6e248b4d1aafc788686b8d5d427d3ec35c29f4cb45843d8cd6a5feab42f313e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002df1a3d2ce3e8b398c4654a783cfc874f4ae4d8809f6b8023dfb1dfdd1296fd570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000364bbbc7fa9eb3e56328021c0190a5cf37dfa052b969406366c646ed1d3fa4303380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b6502a7cbf8349bc967e9b21d2f9914284f47d49f4b46c1638681d765e0f7c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000298657ceacab2291a68461605f3a66c662b88971fbeb38b1236a8bd58e2c8f975160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d27f892bd22b7637cfb2cf7469db1db8e989ce3624a613d498af0a1c94ca5518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d4ee8a4de5c8fde9107e75730f77d11b2b8cad11abac1f0e0b9f330f8595a52600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003857aca130eb80fd53facca970eca43d4deb54d24a20b0e1c8d0252b0156964e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065a15df23690eeeec133dc4b7b1b2929ea136caefc802ef9f04cba24c759ca37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001615d66511c47a2bd2f981ba911d419a2bcdd75671a71e22733e91985e77de7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016eb4354096025b926d91589b9c8807d98cf2341d870c3f1d8c1c5c127a1b3940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f25cb39838455e0405a23ee305e36ae5cb597461db9f55bad2df30026b951000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c48e0ea23a7a43419e55ff262969f99450c53496e96bac4ebf260249be86dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001253aca869ad456048860294ea2d269bc27f5d1c8648ab9660b498c95e2e780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007692fa763f7c79c79ba360b398f9b888993d25a43e0488bfe264fc666a60c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299965a43802b3ce092a46bf5d1bcacb85a62c98e7bb89a08eac083ec12c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1b77231a98ac334ef91b94c63ca84e51d5d7b2c303da2fdfdcb32986180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000470ade6e1dc49f58c6663c70f69325b248d48040a628987df5549885200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdcd6549b9d4e8b6aaeadb595bf2b183995d2bfc425ab4182885545658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cb4c900c13652c35bbdf40d46d074a6f72e639b6bdbf6d19a88f246380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9fcfdb494f78e39610cf3c4b1fd7a76e3c515cd212b70532330cb7f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d74aba436fef3e1cb8da81b16d06e06aac452aefbff224d1a85627c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840dea87e0ad1e48a01a32685bccab198ad0a1d7432e139b76b9fea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000494de96d3406a50247864065b0dbf113952cc9424eb1b5833f7c680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049f381934c566d8dd2ae55107d64c7e5b0e53fb03c524807e202500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce9ef4bf29a6873f665a24ef78322b72529506574e8393ab518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b4e67e2db1f86dbc827b257dfde2464871e439860faa4fd3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001583ed5d8ba971d838312d872ebd20e442fe64fba5e9740136b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6933f5a9a0cd2833ba0e362d99e087ac296de926a05164170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080ab2fa94b51dd79a6c31038fda53d61a4b0e10e47db210880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321087e17ea4fdfc832c7b7b61c0b3e2cf387f93526e6e8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002555ef5fcdd3feb71793f1ccfcc3b7fa2ac93a33b82cf9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab8ccd3d04797991dafb2acd5e5e7d7d6c3d00c1072b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008574d4304ba76d2b33aa4223c1a647bc8fc02e6d67720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6d618e33bd490411942185eee769aa50e60c04a998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ae92faff63d66e9954ad7d3317727581cad740eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039939f34779e6ee7591b8f0b08137e5c7e3d3fd2d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e2a5e581349e8c095299112e7c5cdd88246c0d7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005795d5b4eda108fda9b36aaad2369fbaf48962000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044d5b93bf7b0eb8cf9909d50f51c3cdc139808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061e04f103ef93041790265e780f5dd71f788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000491d86ca807b910ca546de33d73cf5fd80a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e0f134c093a830c267e07eade757ff24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354d81006ed589c2d76873294eea37fb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa78818294d9f3d12530f9ee7f900180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193406a3306b3b2547ae945ebc30820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec9eed4df386ef9d1496baeabab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e2fa920626c5a606e7c194dbe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000291f245eb3722facfb76103b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5b95c1b8fdbb1c17ea3ff200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dbd81d681ef8aba29bee 0x2db88d0a64348f226508baabb66b9393966a66be9dd219c647a90480a04c79412f953fcea038b7c46f76ffa349f63fe4041d43a667c 0x1527a1e6c6846bf6ed36e1a0aef8f43b5b8a34a914240c26a3dd42b2c5d925f97f6836cd981de45c985b47431b1726dc0f63e632560
]

private theorem c2_LHB_2_hne :
    (bsSlice 8 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LHB_2_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 8 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_2_r0) = true := by decide +kernel

private theorem c2_LHB_2_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (8 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_2_r1) = true := by decide +kernel

private theorem c2_LHB_2_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (8 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_2_r2) = true := by decide +kernel

private theorem c2_LHB_2_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((8 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_2_r3) = true := by decide +kernel

private theorem c2_LHB_2_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 8 4 raw_sep_bpH_cH_2a_uvs) c2_LHB_2_pms = true := by decide +kernel

private theorem c2_LHB_2_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 1534216137417703086 = true := by decide +kernel

private theorem c2_LHB_2_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 78016978556375410 = true := by decide +kernel

private theorem c2_LHB_2_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 205195481774049 = true := by decide +kernel

private theorem c2_LHB_2_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 11247279184608 = true := by decide +kernel

private theorem c2_LHB_2_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 3843343106144 = true := by decide +kernel

private theorem c2_LHB_2_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 961330382342 = true := by decide +kernel

private theorem c2_LHB_2_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 34125071563 = true := by decide +kernel

private theorem c2_LHB_2_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 166614603 = true := by decide +kernel

private theorem c2_LHB_2_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 146722 = true := by decide +kernel

private theorem c2_LHB_2_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2.1 316 = true := by decide +kernel

private theorem c2_LHB_2_hj :
    bsCheckConv80JoinFast c2_LHB_2_pms ((c2_LHB_2_r0 ++ c2_LHB_2_r1) ++ (c2_LHB_2_r2 ++ c2_LHB_2_r3)) st_LHB_ccc2 (1534216137417703086 + 78016978556375410) (205195481774049 + 11247279184608) (3843343106144 + 961330382342) (34125071563 + 166614603) (146722 + 316) = true := by decide +kernel

theorem cert_LHB_ccc2 :
    bTube2DEq (fStageC2Chunk false 8 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc2 = true :=
  cert_fStageC2Chunk_v10 false 8 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a
    c2_LHB_2_r0 c2_LHB_2_r1 c2_LHB_2_r2 c2_LHB_2_r3 c2_LHB_2_pms st_LHB_ccc2 1534216137417703086 78016978556375410 205195481774049 11247279184608 3843343106144 961330382342 34125071563 166614603 146722 316
    eq_pURev_bpL_cH_2a c2_LHB_2_hne c2_LHB_2_hp0 c2_LHB_2_hp1 c2_LHB_2_hp2 c2_LHB_2_hp3 c2_LHB_2_hpm c2_LHB_2_hs0 c2_LHB_2_hs1 c2_LHB_2_hs2 c2_LHB_2_hs3 c2_LHB_2_hs4 c2_LHB_2_hs5 c2_LHB_2_hs6 c2_LHB_2_hs7 c2_LHB_2_hs8 c2_LHB_2_hs9 c2_LHB_2_hj

end TruthMines.UnconditionalPrimeGaps
