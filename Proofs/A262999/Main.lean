import Proofs.A262999.C0
import Proofs.A262999.C1
import Proofs.A262999.C2
import Proofs.A262999.C3
import Proofs.A262999.C4
import Proofs.A262999.C5

set_option linter.style.longLine false
set_option autoImplicit false
set_option Elab.async false

namespace A262999

theorem good0 : GoodL L0 :=
  chkL_sound _ 1 15876 (testBit_sieveW_ds (by norm_num [NMax])) _ 1 0 chunk0 (by decide)

theorem good1 : GoodL L1 :=
  chkL_sound _ 15877 46959 (testBit_sieveW_ds (by norm_num [NMax])) _ 15877 1848 chunk1
    (good0 (15877, 1848) (by decide +kernel))

theorem good2 : GoodL L2 :=
  chkL_sound _ 62836 77790 (testBit_sieveW_ds (by norm_num [NMax])) _ 62836 6304 chunk2
    (good1 (62836, 6304) (by decide +kernel))

theorem good3 : GoodL L3 :=
  chkL_sound _ 140626 108376 (testBit_sieveW_ds (by norm_num [NMax])) _ 140626 13062 chunk3
    (good2 (140626, 13062) (by decide +kernel))

theorem good4 : GoodL L4 :=
  chkL_sound _ 249002 139520 (testBit_sieveW_ds (by norm_num [NMax])) _ 249002 21964 chunk4
    (good3 (249002, 21964) (by decide +kernel))

theorem good5 : GoodL L5 :=
  chkL_sound _ 388522 170632 (testBit_sieveW_ds (by norm_num [NMax])) _ 388522 32949 chunk5
    (good4 (388522, 32949) (by decide +kernel))

theorem good6 : GoodL L6 :=
  chkL_sound _ 559154 201231 (testBit_sieveW_ds (by norm_num [NMax])) _ 559154 46004 chunk6
    (good5 (559154, 46004) (by decide +kernel))

theorem good7 : GoodL L7 :=
  chkL_sound _ 760385 231632 (testBit_sieveW_ds (by norm_num [NMax])) _ 760385 61008 chunk7
    (good6 (760385, 61008) (by decide +kernel))

theorem good8 : GoodL L8 :=
  chkL_sound _ 992017 263304 (testBit_sieveW_ds (by norm_num [NMax])) _ 992017 77928 chunk8
    (good7 (992017, 77928) (by decide +kernel))

theorem good9 : GoodL L9 :=
  chkL_sound _ 1255321 294705 (testBit_sieveW_ds (by norm_num [NMax])) _ 1255321 96843 chunk9
    (good8 (1255321, 96843) (by decide +kernel))

theorem good10 : GoodL L10 :=
  chkL_sound _ 1550026 324991 (testBit_sieveW_ds (by norm_num [NMax])) _ 1550026 117663 chunk10
    (good9 (1550026, 117663) (by decide +kernel))

theorem good11 : GoodL L11 :=
  chkL_sound _ 1875017 356312 (testBit_sieveW_ds (by norm_num [NMax])) _ 1875017 140293 chunk11
    (good10 (1875017, 140293) (by decide +kernel))

theorem good12 : GoodL L12 :=
  chkL_sound _ 2231329 386596 (testBit_sieveW_ds (by norm_num [NMax])) _ 2231329 164802 chunk12
    (good11 (2231329, 164802) (by decide +kernel))

theorem good13 : GoodL L13 :=
  chkL_sound _ 2617925 416640 (testBit_sieveW_ds (by norm_num [NMax])) _ 2617925 191087 chunk13
    (good12 (2617925, 191087) (by decide +kernel))

theorem good14 : GoodL L14 :=
  chkL_sound _ 3034565 448916 (testBit_sieveW_ds (by norm_num [NMax])) _ 3034565 219119 chunk14
    (good13 (3034565, 219119) (by decide +kernel))

theorem good15 : GoodL L15 :=
  chkL_sound _ 3483481 480040 (testBit_sieveW_ds (by norm_num [NMax])) _ 3483481 249063 chunk15
    (good14 (3483481, 249063) (by decide +kernel))

theorem good16 : GoodL L16 :=
  chkL_sound _ 3963521 509705 (testBit_sieveW_ds (by norm_num [NMax])) _ 3963521 280781 chunk16
    (good15 (3963521, 280781) (by decide +kernel))

theorem good17 : GoodL L17 :=
  chkL_sound _ 4473226 522000 (testBit_sieveW_ds (by norm_num [NMax])) _ 4473226 314184 chunk17
    (good16 (4473226, 314184) (by decide +kernel))

theorem good18 : GoodL L18 :=
  chkL_sound _ 4995226 524278 (testBit_sieveW_ds (by norm_num [NMax])) _ 4995226 348208 chunk18
    (good17 (4995226, 348208) (by decide +kernel))

theorem good19 : GoodL L19 :=
  chkL_sound _ 5519504 523523 (testBit_sieveW_ds (by norm_num [NMax])) _ 5519504 382035 chunk19
    (good18 (5519504, 382035) (by decide +kernel))

theorem good20 : GoodL L20 :=
  chkL_sound _ 6043027 521850 (testBit_sieveW_ds (by norm_num [NMax])) _ 6043027 415615 chunk20
    (good19 (6043027, 415615) (by decide +kernel))

theorem good21 : GoodL L21 :=
  chkL_sound _ 6564877 521368 (testBit_sieveW_ds (by norm_num [NMax])) _ 6564877 448906 chunk21
    (good20 (6564877, 448906) (by decide +kernel))

theorem good22 : GoodL L22 :=
  chkL_sound _ 7086245 520706 (testBit_sieveW_ds (by norm_num [NMax])) _ 7086245 482139 chunk22
    (good21 (7086245, 482139) (by decide +kernel))

theorem good23 : GoodL L23 :=
  chkL_sound _ 7606951 523578 (testBit_sieveW_ds (by norm_num [NMax])) _ 7606951 515021 chunk23
    (good22 (7606951, 515021) (by decide +kernel))

theorem good24 : GoodL L24 :=
  chkL_sound _ 8130529 524288 (testBit_sieveW_ds (by norm_num [NMax])) _ 8130529 547949 chunk24
    (good23 (8130529, 547949) (by decide +kernel))

theorem good25 : GoodL L25 :=
  chkL_sound _ 8654817 523654 (testBit_sieveW_ds (by norm_num [NMax])) _ 8654817 580891 chunk25
    (good24 (8654817, 580891) (by decide +kernel))

theorem good26 : GoodL L26 :=
  chkL_sound _ 9178471 521340 (testBit_sieveW_ds (by norm_num [NMax])) _ 9178471 613556 chunk26
    (good25 (9178471, 613556) (by decide +kernel))

theorem good27 : GoodL L27 :=
  chkL_sound _ 9699811 522171 (testBit_sieveW_ds (by norm_num [NMax])) _ 9699811 646039 chunk27
    (good26 (9699811, 646039) (by decide +kernel))

theorem good28 : GoodL L28 :=
  chkL_sound _ 10221982 523303 (testBit_sieveW_ds (by norm_num [NMax])) _ 10221982 678317 chunk28
    (good27 (10221982, 678317) (by decide +kernel))

theorem good29 : GoodL L29 :=
  chkL_sound _ 10745285 524165 (testBit_sieveW_ds (by norm_num [NMax])) _ 10745285 710816 chunk29
    (good28 (10745285, 710816) (by decide +kernel))

theorem good30 : GoodL L30 :=
  chkL_sound _ 11269450 523347 (testBit_sieveW_ds (by norm_num [NMax])) _ 11269450 743129 chunk30
    (good29 (11269450, 743129) (by decide +kernel))

theorem good31 : GoodL L31 :=
  chkL_sound _ 11792797 520407 (testBit_sieveW_ds (by norm_num [NMax])) _ 11792797 775329 chunk31
    (good30 (11792797, 775329) (by decide +kernel))

theorem good32 : GoodL L32 :=
  chkL_sound _ 12313204 521508 (testBit_sieveW_ds (by norm_num [NMax])) _ 12313204 807277 chunk32
    (good31 (12313204, 807277) (by decide +kernel))

theorem good33 : GoodL L33 :=
  chkL_sound _ 12834712 521985 (testBit_sieveW_ds (by norm_num [NMax])) _ 12834712 839219 chunk33
    (good32 (12834712, 839219) (by decide +kernel))

theorem good34 : GoodL L34 :=
  chkL_sound _ 13356697 521850 (testBit_sieveW_ds (by norm_num [NMax])) _ 13356697 870945 chunk34
    (good33 (13356697, 870945) (by decide +kernel))

theorem good35 : GoodL L35 :=
  chkL_sound _ 13878547 523479 (testBit_sieveW_ds (by norm_num [NMax])) _ 13878547 902727 chunk35
    (good34 (13878547, 902727) (by decide +kernel))

theorem good36 : GoodL L36 :=
  chkL_sound _ 14402026 522891 (testBit_sieveW_ds (by norm_num [NMax])) _ 14402026 934560 chunk36
    (good35 (14402026, 934560) (by decide +kernel))

theorem good37 : GoodL L37 :=
  chkL_sound _ 14924917 523545 (testBit_sieveW_ds (by norm_num [NMax])) _ 14924917 966181 chunk37
    (good36 (14924917, 966181) (by decide +kernel))

theorem good38 : GoodL L38 :=
  chkL_sound _ 15448462 521265 (testBit_sieveW_ds (by norm_num [NMax])) _ 15448462 997733 chunk38
    (good37 (15448462, 997733) (by decide +kernel))

theorem good39 : GoodL L39 :=
  chkL_sound _ 15969727 524170 (testBit_sieveW_ds (by norm_num [NMax])) _ 15969727 1029297 chunk39
    (good38 (15969727, 1029297) (by decide +kernel))

theorem good40 : GoodL L40 :=
  chkL_sound _ 16493897 521729 (testBit_sieveW_ds (by norm_num [NMax])) _ 16493897 1060833 chunk40
    (good39 (16493897, 1060833) (by decide +kernel))

theorem good41 : GoodL L41 :=
  chkL_sound _ 17015626 523719 (testBit_sieveW_ds (by norm_num [NMax])) _ 17015626 1092272 chunk41
    (good40 (17015626, 1092272) (by decide +kernel))

theorem good42 : GoodL L42 :=
  chkL_sound _ 17539345 523711 (testBit_sieveW_ds (by norm_num [NMax])) _ 17539345 1123742 chunk42
    (good41 (17539345, 1123742) (by decide +kernel))

theorem good43 : GoodL L43 :=
  chkL_sound _ 18063056 521666 (testBit_sieveW_ds (by norm_num [NMax])) _ 18063056 1155108 chunk43
    (good42 (18063056, 1155108) (by decide +kernel))

theorem good44 : GoodL L44 :=
  chkL_sound _ 18584722 520920 (testBit_sieveW_ds (by norm_num [NMax])) _ 18584722 1186222 chunk44
    (good43 (18584722, 1186222) (by decide +kernel))

theorem good45 : GoodL L45 :=
  chkL_sound _ 19105642 522604 (testBit_sieveW_ds (by norm_num [NMax])) _ 19105642 1217315 chunk45
    (good44 (19105642, 1217315) (by decide +kernel))

theorem good46 : GoodL L46 :=
  chkL_sound _ 19628246 523481 (testBit_sieveW_ds (by norm_num [NMax])) _ 19628246 1248435 chunk46
    (good45 (19628246, 1248435) (by decide +kernel))

theorem good47 : GoodL L47 :=
  chkL_sound _ 20151727 523939 (testBit_sieveW_ds (by norm_num [NMax])) _ 20151727 1279626 chunk47
    (good46 (20151727, 1279626) (by decide +kernel))

theorem good48 : GoodL L48 :=
  chkL_sound _ 20675666 524151 (testBit_sieveW_ds (by norm_num [NMax])) _ 20675666 1310697 chunk48
    (good47 (20675666, 1310697) (by decide +kernel))

theorem good49 : GoodL L49 :=
  chkL_sound _ 21199817 524120 (testBit_sieveW_ds (by norm_num [NMax])) _ 21199817 1341783 chunk49
    (good48 (21199817, 1341783) (by decide +kernel))

theorem good50 : GoodL L50 :=
  chkL_sound _ 21723937 523849 (testBit_sieveW_ds (by norm_num [NMax])) _ 21723937 1372862 chunk50
    (good49 (21723937, 1372862) (by decide +kernel))

theorem good51 : GoodL L51 :=
  chkL_sound _ 22247786 524199 (testBit_sieveW_ds (by norm_num [NMax])) _ 22247786 1403791 chunk51
    (good50 (22247786, 1403791) (by decide +kernel))

theorem good52 : GoodL L52 :=
  chkL_sound _ 22771985 521741 (testBit_sieveW_ds (by norm_num [NMax])) _ 22771985 1434775 chunk52
    (good51 (22771985, 1434775) (by decide +kernel))

theorem good53 : GoodL L53 :=
  chkL_sound _ 23293726 521626 (testBit_sieveW_ds (by norm_num [NMax])) _ 23293726 1465551 chunk53
    (good52 (23293726, 1465551) (by decide +kernel))

theorem good54 : GoodL L54 :=
  chkL_sound _ 23815352 520425 (testBit_sieveW_ds (by norm_num [NMax])) _ 23815352 1496245 chunk54
    (good53 (23815352, 1496245) (by decide +kernel))

theorem good55 : GoodL L55 :=
  chkL_sound _ 24335777 523095 (testBit_sieveW_ds (by norm_num [NMax])) _ 24335777 1526933 chunk55
    (good54 (24335777, 1526933) (by decide +kernel))

theorem good56 : GoodL L56 :=
  chkL_sound _ 24858872 522573 (testBit_sieveW_ds (by norm_num [NMax])) _ 24858872 1557677 chunk56
    (good55 (24858872, 1557677) (by decide +kernel))

theorem good57 : GoodL L57 :=
  chkL_sound _ 25381445 520559 (testBit_sieveW_ds (by norm_num [NMax])) _ 25381445 1588214 chunk57
    (good56 (25381445, 1588214) (by decide +kernel))

theorem good58 : GoodL L58 :=
  chkL_sound _ 25902004 520812 (testBit_sieveW_ds (by norm_num [NMax])) _ 25902004 1618788 chunk58
    (good57 (25902004, 1618788) (by decide +kernel))

theorem good59 : GoodL L59 :=
  chkL_sound _ 26422816 523666 (testBit_sieveW_ds (by norm_num [NMax])) _ 26422816 1649308 chunk59
    (good58 (26422816, 1649308) (by decide +kernel))

theorem good60 : GoodL L60 :=
  chkL_sound _ 26946482 521600 (testBit_sieveW_ds (by norm_num [NMax])) _ 26946482 1679905 chunk60
    (good59 (26946482, 1679905) (by decide +kernel))

theorem good61 : GoodL L61 :=
  chkL_sound _ 27468082 522436 (testBit_sieveW_ds (by norm_num [NMax])) _ 27468082 1710384 chunk61
    (good60 (27468082, 1710384) (by decide +kernel))

theorem good62 : GoodL L62 :=
  chkL_sound _ 27990518 522059 (testBit_sieveW_ds (by norm_num [NMax])) _ 27990518 1740894 chunk62
    (good61 (27990518, 1740894) (by decide +kernel))

theorem good63 : GoodL L63 :=
  chkL_sound _ 28512577 523434 (testBit_sieveW_ds (by norm_num [NMax])) _ 28512577 1771356 chunk63
    (good62 (28512577, 1771356) (by decide +kernel))

theorem good64 : GoodL L64 :=
  chkL_sound _ 29036011 520506 (testBit_sieveW_ds (by norm_num [NMax])) _ 29036011 1801766 chunk64
    (good63 (29036011, 1801766) (by decide +kernel))

theorem good65 : GoodL L65 :=
  chkL_sound _ 29556517 521836 (testBit_sieveW_ds (by norm_num [NMax])) _ 29556517 1832001 chunk65
    (good64 (29556517, 1832001) (by decide +kernel))

theorem good66 : GoodL L66 :=
  chkL_sound _ 30078353 521497 (testBit_sieveW_ds (by norm_num [NMax])) _ 30078353 1862435 chunk66
    (good65 (30078353, 1862435) (by decide +kernel))

theorem good67 : GoodL L67 :=
  chkL_sound _ 30599850 522256 (testBit_sieveW_ds (by norm_num [NMax])) _ 30599850 1892778 chunk67
    (good66 (30599850, 1892778) (by decide +kernel))

theorem good68 : GoodL L68 :=
  chkL_sound _ 31122106 522885 (testBit_sieveW_ds (by norm_num [NMax])) _ 31122106 1922994 chunk68
    (good67 (31122106, 1922994) (by decide +kernel))

theorem good69 : GoodL L69 :=
  chkL_sound _ 31644991 523316 (testBit_sieveW_ds (by norm_num [NMax])) _ 31644991 1953231 chunk69
    (good68 (31644991, 1953231) (by decide +kernel))

theorem good70 : GoodL L70 :=
  chkL_sound _ 32168307 523445 (testBit_sieveW_ds (by norm_num [NMax])) _ 32168307 1983548 chunk70
    (good69 (32168307, 1983548) (by decide +kernel))

theorem good71 : GoodL L71 :=
  chkL_sound _ 32691752 523574 (testBit_sieveW_ds (by norm_num [NMax])) _ 32691752 2013856 chunk71
    (good70 (32691752, 2013856) (by decide +kernel))

theorem good72 : GoodL L72 :=
  chkL_sound _ 33215326 523680 (testBit_sieveW_ds (by norm_num [NMax])) _ 33215326 2044079 chunk72
    (good71 (33215326, 2044079) (by decide +kernel))

theorem good73 : GoodL L73 :=
  chkL_sound _ 33739006 523594 (testBit_sieveW_ds (by norm_num [NMax])) _ 33739006 2074327 chunk73
    (good72 (33739006, 2074327) (by decide +kernel))

theorem good74 : GoodL L74 :=
  chkL_sound _ 34262600 523805 (testBit_sieveW_ds (by norm_num [NMax])) _ 34262600 2104372 chunk74
    (good73 (34262600, 2104372) (by decide +kernel))

theorem good75 : GoodL L75 :=
  chkL_sound _ 34786405 523002 (testBit_sieveW_ds (by norm_num [NMax])) _ 34786405 2134423 chunk75
    (good74 (34786405, 2134423) (by decide +kernel))

theorem good76 : GoodL L76 :=
  chkL_sound _ 35309407 522939 (testBit_sieveW_ds (by norm_num [NMax])) _ 35309407 2164545 chunk76
    (good75 (35309407, 2164545) (by decide +kernel))

theorem good77 : GoodL L77 :=
  chkL_sound _ 35832346 522352 (testBit_sieveW_ds (by norm_num [NMax])) _ 35832346 2194637 chunk77
    (good76 (35832346, 2194637) (by decide +kernel))

theorem good78 : GoodL L78 :=
  chkL_sound _ 36354698 521977 (testBit_sieveW_ds (by norm_num [NMax])) _ 36354698 2224689 chunk78
    (good77 (36354698, 2224689) (by decide +kernel))

theorem good79 : GoodL L79 :=
  chkL_sound _ 36876675 521602 (testBit_sieveW_ds (by norm_num [NMax])) _ 36876675 2254586 chunk79
    (good78 (36876675, 2254586) (by decide +kernel))

theorem good80 : GoodL L80 :=
  chkL_sound _ 37398277 522688 (testBit_sieveW_ds (by norm_num [NMax])) _ 37398277 2284532 chunk80
    (good79 (37398277, 2284532) (by decide +kernel))

theorem good81 : GoodL L81 :=
  chkL_sound _ 37920965 522332 (testBit_sieveW_ds (by norm_num [NMax])) _ 37920965 2314456 chunk81
    (good80 (37920965, 2314456) (by decide +kernel))

theorem good82 : GoodL L82 :=
  chkL_sound _ 38443297 523364 (testBit_sieveW_ds (by norm_num [NMax])) _ 38443297 2344502 chunk82
    (good81 (38443297, 2344502) (by decide +kernel))

theorem good83 : GoodL L83 :=
  chkL_sound _ 38966661 521996 (testBit_sieveW_ds (by norm_num [NMax])) _ 38966661 2374523 chunk83
    (good82 (38966661, 2374523) (by decide +kernel))

theorem good84 : GoodL L84 :=
  chkL_sound _ 39488657 522329 (testBit_sieveW_ds (by norm_num [NMax])) _ 39488657 2404463 chunk84
    (good83 (39488657, 2404463) (by decide +kernel))

theorem good85 : GoodL L85 :=
  chkL_sound _ 40010986 520521 (testBit_sieveW_ds (by norm_num [NMax])) _ 40010986 2434294 chunk85
    (good84 (40010986, 2434294) (by decide +kernel))

theorem good86 : GoodL L86 :=
  chkL_sound _ 40531507 523885 (testBit_sieveW_ds (by norm_num [NMax])) _ 40531507 2464048 chunk86
    (good85 (40531507, 2464048) (by decide +kernel))

theorem good87 : GoodL L87 :=
  chkL_sound _ 41055392 521313 (testBit_sieveW_ds (by norm_num [NMax])) _ 41055392 2493893 chunk87
    (good86 (41055392, 2493893) (by decide +kernel))

theorem good88 : GoodL L88 :=
  chkL_sound _ 41576705 522292 (testBit_sieveW_ds (by norm_num [NMax])) _ 41576705 2523590 chunk88
    (good87 (41576705, 2523590) (by decide +kernel))

theorem good89 : GoodL L89 :=
  chkL_sound _ 42098997 520532 (testBit_sieveW_ds (by norm_num [NMax])) _ 42098997 2553251 chunk89
    (good88 (42098997, 2553251) (by decide +kernel))

theorem good90 : GoodL L90 :=
  chkL_sound _ 42619529 523192 (testBit_sieveW_ds (by norm_num [NMax])) _ 42619529 2582963 chunk90
    (good89 (42619529, 2582963) (by decide +kernel))

theorem good91 : GoodL L91 :=
  chkL_sound _ 43142721 522944 (testBit_sieveW_ds (by norm_num [NMax])) _ 43142721 2612643 chunk91
    (good90 (43142721, 2612643) (by decide +kernel))

theorem good92 : GoodL L92 :=
  chkL_sound _ 43665665 523132 (testBit_sieveW_ds (by norm_num [NMax])) _ 43665665 2642377 chunk92
    (good91 (43665665, 2642377) (by decide +kernel))

theorem good93 : GoodL L93 :=
  chkL_sound _ 44188797 523900 (testBit_sieveW_ds (by norm_num [NMax])) _ 44188797 2672063 chunk93
    (good92 (44188797, 2672063) (by decide +kernel))

theorem good94 : GoodL L94 :=
  chkL_sound _ 44712697 521620 (testBit_sieveW_ds (by norm_num [NMax])) _ 44712697 2701888 chunk94
    (good93 (44712697, 2701888) (by decide +kernel))

theorem good95 : GoodL L95 :=
  chkL_sound _ 45234317 521476 (testBit_sieveW_ds (by norm_num [NMax])) _ 45234317 2731500 chunk95
    (good94 (45234317, 2731500) (by decide +kernel))

theorem good96 : GoodL L96 :=
  chkL_sound _ 45755793 521218 (testBit_sieveW_ds (by norm_num [NMax])) _ 45755793 2761241 chunk96
    (good95 (45755793, 2761241) (by decide +kernel))

theorem good97 : GoodL L97 :=
  chkL_sound _ 46277011 522271 (testBit_sieveW_ds (by norm_num [NMax])) _ 46277011 2790700 chunk97
    (good96 (46277011, 2790700) (by decide +kernel))

theorem good98 : GoodL L98 :=
  chkL_sound _ 46799282 522575 (testBit_sieveW_ds (by norm_num [NMax])) _ 46799282 2820323 chunk98
    (good97 (46799282, 2820323) (by decide +kernel))

theorem good99 : GoodL L99 :=
  chkL_sound _ 47321857 523033 (testBit_sieveW_ds (by norm_num [NMax])) _ 47321857 2849889 chunk99
    (good98 (47321857, 2849889) (by decide +kernel))

theorem good100 : GoodL L100 :=
  chkL_sound _ 47844890 523641 (testBit_sieveW_ds (by norm_num [NMax])) _ 47844890 2879395 chunk100
    (good99 (47844890, 2879395) (by decide +kernel))

theorem good101 : GoodL L101 :=
  chkL_sound _ 48368531 522686 (testBit_sieveW_ds (by norm_num [NMax])) _ 48368531 2908907 chunk101
    (good100 (48368531, 2908907) (by decide +kernel))

theorem good102 : GoodL L102 :=
  chkL_sound _ 48891217 523817 (testBit_sieveW_ds (by norm_num [NMax])) _ 48891217 2938408 chunk102
    (good101 (48891217, 2938408) (by decide +kernel))

theorem good103 : GoodL L103 :=
  chkL_sound _ 49415034 524084 (testBit_sieveW_ds (by norm_num [NMax])) _ 49415034 2968026 chunk103
    (good102 (49415034, 2968026) (by decide +kernel))

theorem good104 : GoodL L104 :=
  chkL_sound _ 49939118 521014 (testBit_sieveW_ds (by norm_num [NMax])) _ 49939118 2997708 chunk104
    (good103 (49939118, 2997708) (by decide +kernel))

theorem good105 : GoodL L105 :=
  chkL_sound _ 50460132 523718 (testBit_sieveW_ds (by norm_num [NMax])) _ 50460132 3027034 chunk105
    (good104 (50460132, 3027034) (by decide +kernel))

theorem good106 : GoodL L106 :=
  chkL_sound _ 50983850 522326 (testBit_sieveW_ds (by norm_num [NMax])) _ 50983850 3056569 chunk106
    (good105 (50983850, 3056569) (by decide +kernel))

theorem good107 : GoodL L107 :=
  chkL_sound _ 51506176 521194 (testBit_sieveW_ds (by norm_num [NMax])) _ 51506176 3085971 chunk107
    (good106 (51506176, 3085971) (by decide +kernel))

theorem good108 : GoodL L108 :=
  chkL_sound _ 52027370 520632 (testBit_sieveW_ds (by norm_num [NMax])) _ 52027370 3115368 chunk108
    (good107 (52027370, 3115368) (by decide +kernel))

theorem good109 : GoodL L109 :=
  chkL_sound _ 52548002 523224 (testBit_sieveW_ds (by norm_num [NMax])) _ 52548002 3144600 chunk109
    (good108 (52548002, 3144600) (by decide +kernel))

theorem good110 : GoodL L110 :=
  chkL_sound _ 53071226 524095 (testBit_sieveW_ds (by norm_num [NMax])) _ 53071226 3174039 chunk110
    (good109 (53071226, 3174039) (by decide +kernel))

theorem good111 : GoodL L111 :=
  chkL_sound _ 53595321 521086 (testBit_sieveW_ds (by norm_num [NMax])) _ 53595321 3203445 chunk111
    (good110 (53595321, 3203445) (by decide +kernel))

theorem good112 : GoodL L112 :=
  chkL_sound _ 54116407 521425 (testBit_sieveW_ds (by norm_num [NMax])) _ 54116407 3232731 chunk112
    (good111 (54116407, 3232731) (by decide +kernel))

theorem good113 : GoodL L113 :=
  chkL_sound _ 54637832 523925 (testBit_sieveW_ds (by norm_num [NMax])) _ 54637832 3261958 chunk113
    (good112 (54637832, 3261958) (by decide +kernel))

theorem good114 : GoodL L114 :=
  chkL_sound _ 55161757 523784 (testBit_sieveW_ds (by norm_num [NMax])) _ 55161757 3291317 chunk114
    (good113 (55161757, 3291317) (by decide +kernel))

theorem good115 : GoodL L115 :=
  chkL_sound _ 55685541 520963 (testBit_sieveW_ds (by norm_num [NMax])) _ 55685541 3320675 chunk115
    (good114 (55685541, 3320675) (by decide +kernel))

theorem good116 : GoodL L116 :=
  chkL_sound _ 56206504 520723 (testBit_sieveW_ds (by norm_num [NMax])) _ 56206504 3350002 chunk116
    (good115 (56206504, 3350002) (by decide +kernel))

theorem good117 : GoodL L117 :=
  chkL_sound _ 56727227 523124 (testBit_sieveW_ds (by norm_num [NMax])) _ 56727227 3379164 chunk117
    (good116 (56727227, 3379164) (by decide +kernel))

theorem good118 : GoodL L118 :=
  chkL_sound _ 57250351 522968 (testBit_sieveW_ds (by norm_num [NMax])) _ 57250351 3408468 chunk118
    (good117 (57250351, 3408468) (by decide +kernel))

theorem good119 : GoodL L119 :=
  chkL_sound _ 57773319 524003 (testBit_sieveW_ds (by norm_num [NMax])) _ 57773319 3437704 chunk119
    (good118 (57773319, 3437704) (by decide +kernel))

theorem good120 : GoodL L120 :=
  chkL_sound _ 58297322 520336 (testBit_sieveW_ds (by norm_num [NMax])) _ 58297322 3466998 chunk120
    (good119 (58297322, 3466998) (by decide +kernel))

theorem good121 : GoodL L121 :=
  chkL_sound _ 58817658 522648 (testBit_sieveW_ds (by norm_num [NMax])) _ 58817658 3496182 chunk121
    (good120 (58817658, 3496182) (by decide +kernel))

theorem good122 : GoodL L122 :=
  chkL_sound _ 59340306 520864 (testBit_sieveW_ds (by norm_num [NMax])) _ 59340306 3525296 chunk122
    (good121 (59340306, 3525296) (by decide +kernel))

theorem good123 : GoodL L123 :=
  chkL_sound _ 59861170 523386 (testBit_sieveW_ds (by norm_num [NMax])) _ 59861170 3554390 chunk123
    (good122 (59861170, 3554390) (by decide +kernel))

theorem good124 : GoodL L124 :=
  chkL_sound _ 60384556 521957 (testBit_sieveW_ds (by norm_num [NMax])) _ 60384556 3583587 chunk124
    (good123 (60384556, 3583587) (by decide +kernel))

theorem good125 : GoodL L125 :=
  chkL_sound _ 60906513 523666 (testBit_sieveW_ds (by norm_num [NMax])) _ 60906513 3612807 chunk125
    (good124 (60906513, 3612807) (by decide +kernel))

theorem good126 : GoodL L126 :=
  chkL_sound _ 61430179 522463 (testBit_sieveW_ds (by norm_num [NMax])) _ 61430179 3641868 chunk126
    (good125 (61430179, 3641868) (by decide +kernel))

theorem good127 : GoodL L127 :=
  chkL_sound _ 61952642 520575 (testBit_sieveW_ds (by norm_num [NMax])) _ 61952642 3670970 chunk127
    (good126 (61952642, 3670970) (by decide +kernel))

theorem good128 : GoodL L128 :=
  chkL_sound _ 62473217 522753 (testBit_sieveW_ds (by norm_num [NMax])) _ 62473217 3700009 chunk128
    (good127 (62473217, 3700009) (by decide +kernel))

theorem good129 : GoodL L129 :=
  chkL_sound _ 62995970 520212 (testBit_sieveW_ds (by norm_num [NMax])) _ 62995970 3729091 chunk129
    (good128 (62995970, 3729091) (by decide +kernel))

theorem good130 : GoodL L130 :=
  chkL_sound _ 63516182 524015 (testBit_sieveW_ds (by norm_num [NMax])) _ 63516182 3758043 chunk130
    (good129 (63516182, 3758043) (by decide +kernel))

theorem good131 : GoodL L131 :=
  chkL_sound _ 64040197 521029 (testBit_sieveW_ds (by norm_num [NMax])) _ 64040197 3787294 chunk131
    (good130 (64040197, 3787294) (by decide +kernel))

theorem good132 : GoodL L132 :=
  chkL_sound _ 64561226 523903 (testBit_sieveW_ds (by norm_num [NMax])) _ 64561226 3816296 chunk132
    (good131 (64561226, 3816296) (by decide +kernel))

theorem good133 : GoodL L133 :=
  chkL_sound _ 65085129 521753 (testBit_sieveW_ds (by norm_num [NMax])) _ 65085129 3845298 chunk133
    (good132 (65085129, 3845298) (by decide +kernel))

theorem good134 : GoodL L134 :=
  chkL_sound _ 65606882 523869 (testBit_sieveW_ds (by norm_num [NMax])) _ 65606882 3874261 chunk134
    (good133 (65606882, 3874261) (by decide +kernel))

theorem good135 : GoodL L135 :=
  chkL_sound _ 66130751 524242 (testBit_sieveW_ds (by norm_num [NMax])) _ 66130751 3903430 chunk135
    (good134 (66130751, 3903430) (by decide +kernel))

theorem good136 : GoodL L136 :=
  chkL_sound _ 66654993 523520 (testBit_sieveW_ds (by norm_num [NMax])) _ 66654993 3932642 chunk136
    (good135 (66654993, 3932642) (by decide +kernel))

theorem good137 : GoodL L137 :=
  chkL_sound _ 67178513 521472 (testBit_sieveW_ds (by norm_num [NMax])) _ 67178513 3961638 chunk137
    (good136 (67178513, 3961638) (by decide +kernel))

theorem good138 : GoodL L138 :=
  chkL_sound _ 67699985 521152 (testBit_sieveW_ds (by norm_num [NMax])) _ 67699985 3990671 chunk138
    (good137 (67699985, 3990671) (by decide +kernel))

theorem good139 : GoodL L139 :=
  chkL_sound _ 68221137 522539 (testBit_sieveW_ds (by norm_num [NMax])) _ 68221137 4019581 chunk139
    (good138 (68221137, 4019581) (by decide +kernel))

theorem good140 : GoodL L140 :=
  chkL_sound _ 68743676 520986 (testBit_sieveW_ds (by norm_num [NMax])) _ 68743676 4048483 chunk140
    (good139 (68743676, 4048483) (by decide +kernel))

theorem good141 : GoodL L141 :=
  chkL_sound _ 69264662 522922 (testBit_sieveW_ds (by norm_num [NMax])) _ 69264662 4077236 chunk141
    (good140 (69264662, 4077236) (by decide +kernel))

theorem good142 : GoodL L142 :=
  chkL_sound _ 69787584 520642 (testBit_sieveW_ds (by norm_num [NMax])) _ 69787584 4106382 chunk142
    (good141 (69787584, 4106382) (by decide +kernel))

theorem good143 : GoodL L143 :=
  chkL_sound _ 70308226 520831 (testBit_sieveW_ds (by norm_num [NMax])) _ 70308226 4135143 chunk143
    (good142 (70308226, 4135143) (by decide +kernel))

theorem good144 : GoodL L144 :=
  chkL_sound _ 70829057 522753 (testBit_sieveW_ds (by norm_num [NMax])) _ 70829057 4163917 chunk144
    (good143 (70829057, 4163917) (by decide +kernel))

theorem good145 : GoodL L145 :=
  chkL_sound _ 71351810 522246 (testBit_sieveW_ds (by norm_num [NMax])) _ 71351810 4192820 chunk145
    (good144 (71351810, 4192820) (by decide +kernel))

theorem good146 : GoodL L146 :=
  chkL_sound _ 71874056 520569 (testBit_sieveW_ds (by norm_num [NMax])) _ 71874056 4221738 chunk146
    (good145 (71874056, 4221738) (by decide +kernel))

theorem good147 : GoodL L147 :=
  chkL_sound _ 72394625 523993 (testBit_sieveW_ds (by norm_num [NMax])) _ 72394625 4250625 chunk147
    (good146 (72394625, 4250625) (by decide +kernel))

theorem good148 : GoodL L148 :=
  chkL_sound _ 72918618 522523 (testBit_sieveW_ds (by norm_num [NMax])) _ 72918618 4279560 chunk148
    (good147 (72918618, 4279560) (by decide +kernel))

theorem good149 : GoodL L149 :=
  chkL_sound _ 73441141 522063 (testBit_sieveW_ds (by norm_num [NMax])) _ 73441141 4308346 chunk149
    (good148 (73441141, 4308346) (by decide +kernel))

theorem good150 : GoodL L150 :=
  chkL_sound _ 73963204 523912 (testBit_sieveW_ds (by norm_num [NMax])) _ 73963204 4337249 chunk150
    (good149 (73963204, 4337249) (by decide +kernel))

theorem good151 : GoodL L151 :=
  chkL_sound _ 74487116 521705 (testBit_sieveW_ds (by norm_num [NMax])) _ 74487116 4366013 chunk151
    (good150 (74487116, 4366013) (by decide +kernel))

theorem good152 : GoodL L152 :=
  chkL_sound _ 75008821 523471 (testBit_sieveW_ds (by norm_num [NMax])) _ 75008821 4394803 chunk152
    (good151 (75008821, 4394803) (by decide +kernel))

theorem good153 : GoodL L153 :=
  chkL_sound _ 75532292 523550 (testBit_sieveW_ds (by norm_num [NMax])) _ 75532292 4423759 chunk153
    (good152 (75532292, 4423759) (by decide +kernel))

theorem good154 : GoodL L154 :=
  chkL_sound _ 76055842 524160 (testBit_sieveW_ds (by norm_num [NMax])) _ 76055842 4452678 chunk154
    (good153 (76055842, 4452678) (by decide +kernel))

theorem good155 : GoodL L155 :=
  chkL_sound _ 76580002 521248 (testBit_sieveW_ds (by norm_num [NMax])) _ 76580002 4481452 chunk155
    (good154 (76580002, 4481452) (by decide +kernel))

theorem good156 : GoodL L156 :=
  chkL_sound _ 77101250 522417 (testBit_sieveW_ds (by norm_num [NMax])) _ 77101250 4510131 chunk156
    (good155 (77101250, 4510131) (by decide +kernel))

theorem good157 : GoodL L157 :=
  chkL_sound _ 77623667 521934 (testBit_sieveW_ds (by norm_num [NMax])) _ 77623667 4538830 chunk157
    (good156 (77623667, 4538830) (by decide +kernel))

theorem good158 : GoodL L158 :=
  chkL_sound _ 78145601 524096 (testBit_sieveW_ds (by norm_num [NMax])) _ 78145601 4567587 chunk158
    (good157 (78145601, 4567587) (by decide +kernel))

theorem good159 : GoodL L159 :=
  chkL_sound _ 78669697 522505 (testBit_sieveW_ds (by norm_num [NMax])) _ 78669697 4596297 chunk159
    (good158 (78669697, 4596297) (by decide +kernel))

theorem good160 : GoodL L160 :=
  chkL_sound _ 79192202 522050 (testBit_sieveW_ds (by norm_num [NMax])) _ 79192202 4625048 chunk160
    (good159 (79192202, 4625048) (by decide +kernel))

theorem good161 : GoodL L161 :=
  chkL_sound _ 79714252 522623 (testBit_sieveW_ds (by norm_num [NMax])) _ 79714252 4653723 chunk161
    (good160 (79714252, 4653723) (by decide +kernel))

theorem good162 : GoodL L162 :=
  chkL_sound _ 80236875 520208 (testBit_sieveW_ds (by norm_num [NMax])) _ 80236875 4682333 chunk162
    (good161 (80236875, 4682333) (by decide +kernel))

theorem good163 : GoodL L163 :=
  chkL_sound _ 80757083 521889 (testBit_sieveW_ds (by norm_num [NMax])) _ 80757083 4711009 chunk163
    (good162 (80757083, 4711009) (by decide +kernel))

theorem good164 : GoodL L164 :=
  chkL_sound _ 81278972 523570 (testBit_sieveW_ds (by norm_num [NMax])) _ 81278972 4739854 chunk164
    (good163 (81278972, 4739854) (by decide +kernel))

theorem good165 : GoodL L165 :=
  chkL_sound _ 81802542 521155 (testBit_sieveW_ds (by norm_num [NMax])) _ 81802542 4768529 chunk165
    (good164 (81802542, 4768529) (by decide +kernel))

theorem good166 : GoodL L166 :=
  chkL_sound _ 82323697 522708 (testBit_sieveW_ds (by norm_num [NMax])) _ 82323697 4797119 chunk166
    (good165 (82323697, 4797119) (by decide +kernel))

theorem good167 : GoodL L167 :=
  chkL_sound _ 82846405 524020 (testBit_sieveW_ds (by norm_num [NMax])) _ 82846405 4825873 chunk167
    (good166 (82846405, 4825873) (by decide +kernel))

theorem good168 : GoodL L168 :=
  chkL_sound _ 83370425 520953 (testBit_sieveW_ds (by norm_num [NMax])) _ 83370425 4854495 chunk168
    (good167 (83370425, 4854495) (by decide +kernel))

theorem good169 : GoodL L169 :=
  chkL_sound _ 83891378 524144 (testBit_sieveW_ds (by norm_num [NMax])) _ 83891378 4883092 chunk169
    (good168 (83891378, 4883092) (by decide +kernel))

theorem good170 : GoodL L170 :=
  chkL_sound _ 84415522 520540 (testBit_sieveW_ds (by norm_num [NMax])) _ 84415522 4911761 chunk170
    (good169 (84415522, 4911761) (by decide +kernel))

theorem good171 : GoodL L171 :=
  chkL_sound _ 84936062 522140 (testBit_sieveW_ds (by norm_num [NMax])) _ 84936062 4940196 chunk171
    (good170 (84936062, 4940196) (by decide +kernel))

theorem good172 : GoodL L172 :=
  chkL_sound _ 85458202 523740 (testBit_sieveW_ds (by norm_num [NMax])) _ 85458202 4968825 chunk172
    (good171 (85458202, 4968825) (by decide +kernel))

theorem good173 : GoodL L173 :=
  chkL_sound _ 85981942 520379 (testBit_sieveW_ds (by norm_num [NMax])) _ 85981942 4997493 chunk173
    (good172 (85981942, 4997493) (by decide +kernel))

theorem good174 : GoodL L174 :=
  chkL_sound _ 86502321 522804 (testBit_sieveW_ds (by norm_num [NMax])) _ 86502321 5025957 chunk174
    (good173 (86502321, 5025957) (by decide +kernel))

theorem good175 : GoodL L175 :=
  chkL_sound _ 87025125 523460 (testBit_sieveW_ds (by norm_num [NMax])) _ 87025125 5054594 chunk175
    (good174 (87025125, 5054594) (by decide +kernel))

theorem good176 : GoodL L176 :=
  chkL_sound _ 87548585 521868 (testBit_sieveW_ds (by norm_num [NMax])) _ 87548585 5083156 chunk176
    (good175 (87548585, 5083156) (by decide +kernel))

theorem good177 : GoodL L177 :=
  chkL_sound _ 88070453 523484 (testBit_sieveW_ds (by norm_num [NMax])) _ 88070453 5111753 chunk177
    (good176 (88070453, 5111753) (by decide +kernel))

theorem good178 : GoodL L178 :=
  chkL_sound _ 88593937 523989 (testBit_sieveW_ds (by norm_num [NMax])) _ 88593937 5140253 chunk178
    (good177 (88593937, 5140253) (by decide +kernel))

theorem good179 : GoodL L179 :=
  chkL_sound _ 89117926 521430 (testBit_sieveW_ds (by norm_num [NMax])) _ 89117926 5168996 chunk179
    (good178 (89117926, 5168996) (by decide +kernel))

theorem good180 : GoodL L180 :=
  chkL_sound _ 89639356 522951 (testBit_sieveW_ds (by norm_num [NMax])) _ 89639356 5197408 chunk180
    (good179 (89639356, 5197408) (by decide +kernel))

theorem good181 : GoodL L181 :=
  chkL_sound _ 90162307 523293 (testBit_sieveW_ds (by norm_num [NMax])) _ 90162307 5225879 chunk181
    (good180 (90162307, 5225879) (by decide +kernel))

theorem good182 : GoodL L182 :=
  chkL_sound _ 90685600 520997 (testBit_sieveW_ds (by norm_num [NMax])) _ 90685600 5254464 chunk182
    (good181 (90685600, 5254464) (by decide +kernel))

theorem good183 : GoodL L183 :=
  chkL_sound _ 91206597 524240 (testBit_sieveW_ds (by norm_num [NMax])) _ 91206597 5282946 chunk183
    (good182 (91206597, 5282946) (by decide +kernel))

theorem good184 : GoodL L184 :=
  chkL_sound _ 91730837 523605 (testBit_sieveW_ds (by norm_num [NMax])) _ 91730837 5311639 chunk184
    (good183 (91730837, 5311639) (by decide +kernel))

theorem good185 : GoodL L185 :=
  chkL_sound _ 92254442 520983 (testBit_sieveW_ds (by norm_num [NMax])) _ 92254442 5340083 chunk185
    (good184 (92254442, 5340083) (by decide +kernel))

theorem good186 : GoodL L186 :=
  chkL_sound _ 92775425 520857 (testBit_sieveW_ds (by norm_num [NMax])) _ 92775425 5368486 chunk186
    (good185 (92775425, 5368486) (by decide +kernel))

theorem good187 : GoodL L187 :=
  chkL_sound _ 93296282 522315 (testBit_sieveW_ds (by norm_num [NMax])) _ 93296282 5396766 chunk187
    (good186 (93296282, 5396766) (by decide +kernel))

theorem good188 : GoodL L188 :=
  chkL_sound _ 93818597 523773 (testBit_sieveW_ds (by norm_num [NMax])) _ 93818597 5425224 chunk188
    (good187 (93818597, 5425224) (by decide +kernel))

theorem good189 : GoodL L189 :=
  chkL_sound _ 94342370 520474 (testBit_sieveW_ds (by norm_num [NMax])) _ 94342370 5453788 chunk189
    (good188 (94342370, 5453788) (by decide +kernel))

theorem good190 : GoodL L190 :=
  chkL_sound _ 94862844 524115 (testBit_sieveW_ds (by norm_num [NMax])) _ 94862844 5482218 chunk190
    (good189 (94862844, 5482218) (by decide +kernel))

theorem good191 : GoodL L191 :=
  chkL_sound _ 95386959 521463 (testBit_sieveW_ds (by norm_num [NMax])) _ 95386959 5510753 chunk191
    (good190 (95386959, 5510753) (by decide +kernel))

theorem good192 : GoodL L192 :=
  chkL_sound _ 95908422 523979 (testBit_sieveW_ds (by norm_num [NMax])) _ 95908422 5539191 chunk192
    (good191 (95908422, 5539191) (by decide +kernel))

theorem good193 : GoodL L193 :=
  chkL_sound _ 96432401 521642 (testBit_sieveW_ds (by norm_num [NMax])) _ 96432401 5567650 chunk193
    (good192 (96432401, 5567650) (by decide +kernel))

theorem good194 : GoodL L194 :=
  chkL_sound _ 96954043 522087 (testBit_sieveW_ds (by norm_num [NMax])) _ 96954043 5596032 chunk194
    (good193 (96954043, 5596032) (by decide +kernel))

theorem good195 : GoodL L195 :=
  chkL_sound _ 97476130 520967 (testBit_sieveW_ds (by norm_num [NMax])) _ 97476130 5624405 chunk195
    (good194 (97476130, 5624405) (by decide +kernel))

theorem good196 : GoodL L196 :=
  chkL_sound _ 97997097 522762 (testBit_sieveW_ds (by norm_num [NMax])) _ 97997097 5652843 chunk196
    (good195 (97997097, 5652843) (by decide +kernel))

theorem good197 : GoodL L197 :=
  chkL_sound _ 98519859 522446 (testBit_sieveW_ds (by norm_num [NMax])) _ 98519859 5681205 chunk197
    (good196 (98519859, 5681205) (by decide +kernel))

theorem good198 : GoodL L198 :=
  chkL_sound _ 99042305 522276 (testBit_sieveW_ds (by norm_num [NMax])) _ 99042305 5709498 chunk198
    (good197 (99042305, 5709498) (by decide +kernel))

theorem good199 : GoodL L199 :=
  chkL_sound _ 99564581 523628 (testBit_sieveW_ds (by norm_num [NMax])) _ 99564581 5737754 chunk199
    (good198 (99564581, 5737754) (by decide +kernel))

theorem good200 : GoodL L200 :=
  chkL_sound _ 100088209 520884 (testBit_sieveW_ds (by norm_num [NMax])) _ 100088209 5766231 chunk200
    (good199 (100088209, 5766231) (by decide +kernel))

theorem good201 : GoodL L201 :=
  chkL_sound _ 100609093 520535 (testBit_sieveW_ds (by norm_num [NMax])) _ 100609093 5794481 chunk201
    (good200 (100609093, 5794481) (by decide +kernel))

theorem good202 : GoodL L202 :=
  chkL_sound _ 101129628 522784 (testBit_sieveW_ds (by norm_num [NMax])) _ 101129628 5822726 chunk202
    (good201 (101129628, 5822726) (by decide +kernel))

theorem good203 : GoodL L203 :=
  chkL_sound _ 101652412 523349 (testBit_sieveW_ds (by norm_num [NMax])) _ 101652412 5851121 chunk203
    (good202 (101652412, 5851121) (by decide +kernel))

theorem good204 : GoodL L204 :=
  chkL_sound _ 102175761 522196 (testBit_sieveW_ds (by norm_num [NMax])) _ 102175761 5879552 chunk204
    (good203 (102175761, 5879552) (by decide +kernel))

theorem good205 : GoodL L205 :=
  chkL_sound _ 102697957 522764 (testBit_sieveW_ds (by norm_num [NMax])) _ 102697957 5907934 chunk205
    (good204 (102697957, 5907934) (by decide +kernel))

theorem good206 : GoodL L206 :=
  chkL_sound _ 103220721 524090 (testBit_sieveW_ds (by norm_num [NMax])) _ 103220721 5936230 chunk206
    (good205 (103220721, 5936230) (by decide +kernel))

theorem good207 : GoodL L207 :=
  chkL_sound _ 103744811 523807 (testBit_sieveW_ds (by norm_num [NMax])) _ 103744811 5964635 chunk207
    (good206 (103744811, 5964635) (by decide +kernel))

theorem good208 : GoodL L208 :=
  chkL_sound _ 104268618 524101 (testBit_sieveW_ds (by norm_num [NMax])) _ 104268618 5993177 chunk208
    (good207 (104268618, 5993177) (by decide +kernel))

theorem good209 : GoodL L209 :=
  chkL_sound _ 104792719 524118 (testBit_sieveW_ds (by norm_num [NMax])) _ 104792719 6021440 chunk209
    (good208 (104792719, 6021440) (by decide +kernel))

theorem good210 : GoodL L210 :=
  chkL_sound _ 105316837 520782 (testBit_sieveW_ds (by norm_num [NMax])) _ 105316837 6049837 chunk210
    (good209 (105316837, 6049837) (by decide +kernel))

theorem good211 : GoodL L211 :=
  chkL_sound _ 105837619 520351 (testBit_sieveW_ds (by norm_num [NMax])) _ 105837619 6078027 chunk211
    (good210 (105837619, 6078027) (by decide +kernel))

theorem good212 : GoodL L212 :=
  chkL_sound _ 106357970 521541 (testBit_sieveW_ds (by norm_num [NMax])) _ 106357970 6106107 chunk212
    (good211 (106357970, 6106107) (by decide +kernel))

theorem good213 : GoodL L213 :=
  chkL_sound _ 106879511 520522 (testBit_sieveW_ds (by norm_num [NMax])) _ 106879511 6134324 chunk213
    (good212 (106879511, 6134324) (by decide +kernel))

theorem good214 : GoodL L214 :=
  chkL_sound _ 107400033 524150 (testBit_sieveW_ds (by norm_num [NMax])) _ 107400033 6162586 chunk214
    (good213 (107400033, 6162586) (by decide +kernel))

theorem good215 : GoodL L215 :=
  chkL_sound _ 107924183 523007 (testBit_sieveW_ds (by norm_num [NMax])) _ 107924183 6190916 chunk215
    (good214 (107924183, 6190916) (by decide +kernel))

theorem good216 : GoodL L216 :=
  chkL_sound _ 108447190 522610 (testBit_sieveW_ds (by norm_num [NMax])) _ 108447190 6219280 chunk216
    (good215 (108447190, 6219280) (by decide +kernel))

theorem good217 : GoodL L217 :=
  chkL_sound _ 108969800 521396 (testBit_sieveW_ds (by norm_num [NMax])) _ 108969800 6247543 chunk217
    (good216 (108969800, 6247543) (by decide +kernel))

theorem good218 : GoodL L218 :=
  chkL_sound _ 109491196 522621 (testBit_sieveW_ds (by norm_num [NMax])) _ 109491196 6275766 chunk218
    (good217 (109491196, 6275766) (by decide +kernel))

theorem good219 : GoodL L219 :=
  chkL_sound _ 110013817 522330 (testBit_sieveW_ds (by norm_num [NMax])) _ 110013817 6304066 chunk219
    (good218 (110013817, 6304066) (by decide +kernel))

theorem good220 : GoodL L220 :=
  chkL_sound _ 110536147 521010 (testBit_sieveW_ds (by norm_num [NMax])) _ 110536147 6332126 chunk220
    (good219 (110536147, 6332126) (by decide +kernel))

theorem good221 : GoodL L221 :=
  chkL_sound _ 111057157 522235 (testBit_sieveW_ds (by norm_num [NMax])) _ 111057157 6360312 chunk221
    (good220 (111057157, 6360312) (by decide +kernel))

theorem good222 : GoodL L222 :=
  chkL_sound _ 111579392 523460 (testBit_sieveW_ds (by norm_num [NMax])) _ 111579392 6388335 chunk222
    (good221 (111579392, 6388335) (by decide +kernel))

theorem good223 : GoodL L223 :=
  chkL_sound _ 112102852 523981 (testBit_sieveW_ds (by norm_num [NMax])) _ 112102852 6416682 chunk223
    (good222 (112102852, 6416682) (by decide +kernel))

theorem good224 : GoodL L224 :=
  chkL_sound _ 112626833 523033 (testBit_sieveW_ds (by norm_num [NMax])) _ 112626833 6444884 chunk224
    (good223 (112626833, 6444884) (by decide +kernel))

theorem good225 : GoodL L225 :=
  chkL_sound _ 113149866 523830 (testBit_sieveW_ds (by norm_num [NMax])) _ 113149866 6473247 chunk225
    (good224 (113149866, 6473247) (by decide +kernel))

theorem good226 : GoodL L226 :=
  chkL_sound _ 113673696 524229 (testBit_sieveW_ds (by norm_num [NMax])) _ 113673696 6501301 chunk226
    (good225 (113673696, 6501301) (by decide +kernel))

theorem good227 : GoodL L227 :=
  chkL_sound _ 114197925 522595 (testBit_sieveW_ds (by norm_num [NMax])) _ 114197925 6529533 chunk227
    (good226 (114197925, 6529533) (by decide +kernel))

theorem good228 : GoodL L228 :=
  chkL_sound _ 114720520 523802 (testBit_sieveW_ds (by norm_num [NMax])) _ 114720520 6557636 chunk228
    (good227 (114720520, 6557636) (by decide +kernel))

theorem good229 : GoodL L229 :=
  chkL_sound _ 115244322 524048 (testBit_sieveW_ds (by norm_num [NMax])) _ 115244322 6585843 chunk229
    (good228 (115244322, 6585843) (by decide +kernel))

theorem good230 : GoodL L230 :=
  chkL_sound _ 115768370 520506 (testBit_sieveW_ds (by norm_num [NMax])) _ 115768370 6614065 chunk230
    (good229 (115768370, 6614065) (by decide +kernel))

theorem good231 : GoodL L231 :=
  chkL_sound _ 116288876 523989 (testBit_sieveW_ds (by norm_num [NMax])) _ 116288876 6642169 chunk231
    (good230 (116288876, 6642169) (by decide +kernel))

theorem good232 : GoodL L232 :=
  chkL_sound _ 116812865 523456 (testBit_sieveW_ds (by norm_num [NMax])) _ 116812865 6670364 chunk232
    (good231 (116812865, 6670364) (by decide +kernel))

theorem good233 : GoodL L233 :=
  chkL_sound _ 117336321 520512 (testBit_sieveW_ds (by norm_num [NMax])) _ 117336321 6698546 chunk233
    (good232 (117336321, 6698546) (by decide +kernel))

theorem good234 : GoodL L234 :=
  chkL_sound _ 117856833 521664 (testBit_sieveW_ds (by norm_num [NMax])) _ 117856833 6726548 chunk234
    (good233 (117856833, 6726548) (by decide +kernel))

theorem good235 : GoodL L235 :=
  chkL_sound _ 118378497 522816 (testBit_sieveW_ds (by norm_num [NMax])) _ 118378497 6754558 chunk235
    (good234 (118378497, 6754558) (by decide +kernel))

theorem good236 : GoodL L236 :=
  chkL_sound _ 118901313 523968 (testBit_sieveW_ds (by norm_num [NMax])) _ 118901313 6782653 chunk236
    (good235 (118901313, 6782653) (by decide +kernel))

theorem good237 : GoodL L237 :=
  chkL_sound _ 119425281 521536 (testBit_sieveW_ds (by norm_num [NMax])) _ 119425281 6810692 chunk237
    (good236 (119425281, 6810692) (by decide +kernel))

theorem good238 : GoodL L238 :=
  chkL_sound _ 119946817 523953 (testBit_sieveW_ds (by norm_num [NMax])) _ 119946817 6838827 chunk238
    (good237 (119946817, 6838827) (by decide +kernel))

theorem good239 : GoodL L239 :=
  chkL_sound _ 120470770 524213 (testBit_sieveW_ds (by norm_num [NMax])) _ 120470770 6866957 chunk239
    (good238 (120470770, 6866957) (by decide +kernel))

theorem good240 : GoodL L240 :=
  chkL_sound _ 120994983 521273 (testBit_sieveW_ds (by norm_num [NMax])) _ 120994983 6894995 chunk240
    (good239 (120994983, 6894995) (by decide +kernel))

theorem good241 : GoodL L241 :=
  chkL_sound _ 121516256 524050 (testBit_sieveW_ds (by norm_num [NMax])) _ 121516256 6923061 chunk241
    (good240 (121516256, 6923061) (by decide +kernel))

theorem good242 : GoodL L242 :=
  chkL_sound _ 122040306 522691 (testBit_sieveW_ds (by norm_num [NMax])) _ 122040306 6951224 chunk242
    (good241 (122040306, 6951224) (by decide +kernel))

theorem good243 : GoodL L243 :=
  chkL_sound _ 122562997 521305 (testBit_sieveW_ds (by norm_num [NMax])) _ 122562997 6979115 chunk243
    (good242 (122562997, 6979115) (by decide +kernel))

theorem good244 : GoodL L244 :=
  chkL_sound _ 123084302 522394 (testBit_sieveW_ds (by norm_num [NMax])) _ 123084302 7007158 chunk244
    (good243 (123084302, 7007158) (by decide +kernel))

theorem good245 : GoodL L245 :=
  chkL_sound _ 123606696 523378 (testBit_sieveW_ds (by norm_num [NMax])) _ 123606696 7035286 chunk245
    (good244 (123606696, 7035286) (by decide +kernel))

theorem good246 : GoodL L246 :=
  chkL_sound _ 124130074 524082 (testBit_sieveW_ds (by norm_num [NMax])) _ 124130074 7063376 chunk246
    (good245 (124130074, 7063376) (by decide +kernel))

theorem good247 : GoodL L247 :=
  chkL_sound _ 124654156 521598 (testBit_sieveW_ds (by norm_num [NMax])) _ 124654156 7091559 chunk247
    (good246 (124654156, 7091559) (by decide +kernel))

theorem good248 : GoodL L248 :=
  chkL_sound _ 125175754 522687 (testBit_sieveW_ds (by norm_num [NMax])) _ 125175754 7119528 chunk248
    (good247 (125175754, 7119528) (by decide +kernel))

theorem good249 : GoodL L249 :=
  chkL_sound _ 125698441 523776 (testBit_sieveW_ds (by norm_num [NMax])) _ 125698441 7147543 chunk249
    (good248 (125698441, 7147543) (by decide +kernel))

theorem good250 : GoodL L250 :=
  chkL_sound _ 126222217 520348 (testBit_sieveW_ds (by norm_num [NMax])) _ 126222217 7175768 chunk250
    (good249 (126222217, 7175768) (by decide +kernel))

theorem good251 : GoodL L251 :=
  chkL_sound _ 126742565 522493 (testBit_sieveW_ds (by norm_num [NMax])) _ 126742565 7203652 chunk251
    (good250 (126742565, 7203652) (by decide +kernel))

theorem good252 : GoodL L252 :=
  chkL_sound _ 127265058 523130 (testBit_sieveW_ds (by norm_num [NMax])) _ 127265058 7231655 chunk252
    (good251 (127265058, 7231655) (by decide +kernel))

theorem good253 : GoodL L253 :=
  chkL_sound _ 127788188 524003 (testBit_sieveW_ds (by norm_num [NMax])) _ 127788188 7259648 chunk253
    (good252 (127788188, 7259648) (by decide +kernel))

theorem good254 : GoodL L254 :=
  chkL_sound _ 128312191 521328 (testBit_sieveW_ds (by norm_num [NMax])) _ 128312191 7287720 chunk254
    (good253 (128312191, 7287720) (by decide +kernel))

theorem good255 : GoodL L255 :=
  chkL_sound _ 128833519 522052 (testBit_sieveW_ds (by norm_num [NMax])) _ 128833519 7315759 chunk255
    (good254 (128833519, 7315759) (by decide +kernel))

theorem good256 : GoodL L256 :=
  chkL_sound _ 129355571 523408 (testBit_sieveW_ds (by norm_num [NMax])) _ 129355571 7343731 chunk256
    (good255 (129355571, 7343731) (by decide +kernel))

theorem good257 : GoodL L257 :=
  chkL_sound _ 129878979 524197 (testBit_sieveW_ds (by norm_num [NMax])) _ 129878979 7371798 chunk257
    (good256 (129878979, 7371798) (by decide +kernel))

theorem good258 : GoodL L258 :=
  chkL_sound _ 130403176 521392 (testBit_sieveW_ds (by norm_num [NMax])) _ 130403176 7399683 chunk258
    (good257 (130403176, 7399683) (by decide +kernel))

theorem good259 : GoodL L259 :=
  chkL_sound _ 130924568 521658 (testBit_sieveW_ds (by norm_num [NMax])) _ 130924568 7427662 chunk259
    (good258 (130924568, 7427662) (by decide +kernel))

theorem good260 : GoodL L260 :=
  chkL_sound _ 131446226 524198 (testBit_sieveW_ds (by norm_num [NMax])) _ 131446226 7455602 chunk260
    (good259 (131446226, 7455602) (by decide +kernel))

theorem good261 : GoodL L261 :=
  chkL_sound _ 131970424 521965 (testBit_sieveW_ds (by norm_num [NMax])) _ 131970424 7483612 chunk261
    (good260 (131970424, 7483612) (by decide +kernel))

theorem good262 : GoodL L262 :=
  chkL_sound _ 132492389 523817 (testBit_sieveW_ds (by norm_num [NMax])) _ 132492389 7511481 chunk262
    (good261 (132492389, 7511481) (by decide +kernel))

theorem good263 : GoodL L263 :=
  chkL_sound _ 133016206 522448 (testBit_sieveW_ds (by norm_num [NMax])) _ 133016206 7539469 chunk263
    (good262 (133016206, 7539469) (by decide +kernel))

theorem good264 : GoodL L264 :=
  chkL_sound _ 133538654 523472 (testBit_sieveW_ds (by norm_num [NMax])) _ 133538654 7567390 chunk264
    (good263 (133538654, 7567390) (by decide +kernel))

theorem good265 : GoodL L265 :=
  chkL_sound _ 134062126 521076 (testBit_sieveW_ds (by norm_num [NMax])) _ 134062126 7595229 chunk265
    (good264 (134062126, 7595229) (by decide +kernel))

theorem good266 : GoodL L266 :=
  chkL_sound _ 134583202 520694 (testBit_sieveW_ds (by norm_num [NMax])) _ 134583202 7623119 chunk266
    (good265 (134583202, 7623119) (by decide +kernel))

theorem good267 : GoodL L267 :=
  chkL_sound _ 135103896 522416 (testBit_sieveW_ds (by norm_num [NMax])) _ 135103896 7651094 chunk267
    (good266 (135103896, 7651094) (by decide +kernel))

theorem good268 : GoodL L268 :=
  chkL_sound _ 135626312 523440 (testBit_sieveW_ds (by norm_num [NMax])) _ 135626312 7678842 chunk268
    (good267 (135626312, 7678842) (by decide +kernel))

theorem good269 : GoodL L269 :=
  chkL_sound _ 136149752 520219 (testBit_sieveW_ds (by norm_num [NMax])) _ 136149752 7706671 chunk269
    (good268 (136149752, 7706671) (by decide +kernel))

theorem good270 : GoodL L270 :=
  chkL_sound _ 136669971 521360 (testBit_sieveW_ds (by norm_num [NMax])) _ 136669971 7734643 chunk270
    (good269 (136669971, 7734643) (by decide +kernel))

theorem good271 : GoodL L271 :=
  chkL_sound _ 137191331 522991 (testBit_sieveW_ds (by norm_num [NMax])) _ 137191331 7762363 chunk271
    (good270 (137191331, 7762363) (by decide +kernel))

theorem good272 : GoodL L272 :=
  chkL_sound _ 137714322 522557 (testBit_sieveW_ds (by norm_num [NMax])) _ 137714322 7790354 chunk272
    (good271 (137714322, 7790354) (by decide +kernel))

theorem good273 : GoodL L273 :=
  chkL_sound _ 138236879 524125 (testBit_sieveW_ds (by norm_num [NMax])) _ 138236879 7818071 chunk273
    (good272 (138236879, 7818071) (by decide +kernel))

theorem good274 : GoodL L274 :=
  chkL_sound _ 138761004 508702 (testBit_sieveW_ds (by norm_num [NMax])) _ 138761004 7845991 chunk274
    (good273 (138761004, 7845991) (by decide +kernel))

def tA274 : List ℕ := sA274

theorem gtA274 : GoodL (ptsOf fA 16659 tA274) := good274.of_sub subA274

def tA273 : List ℕ := sA273 ++ tA274

theorem gtA273 : GoodL (ptsOf fA 16628 tA273) := by
  unfold tA273
  rw [ptsOf_append, show 16628 + (sA273).length = 16659 from by decide +kernel]
  exact (good273.of_sub subA273).append gtA274

def tA272 : List ℕ := sA272 ++ tA273

theorem gtA272 : GoodL (ptsOf fA 16596 tA272) := by
  unfold tA272
  rw [ptsOf_append, show 16596 + (sA272).length = 16628 from by decide +kernel]
  exact (good272.of_sub subA272).append gtA273

def tA271 : List ℕ := sA271 ++ tA272

theorem gtA271 : GoodL (ptsOf fA 16565 tA271) := by
  unfold tA271
  rw [ptsOf_append, show 16565 + (sA271).length = 16596 from by decide +kernel]
  exact (good271.of_sub subA271).append gtA272

def tA270 : List ℕ := sA270 ++ tA271

theorem gtA270 : GoodL (ptsOf fA 16533 tA270) := by
  unfold tA270
  rw [ptsOf_append, show 16533 + (sA270).length = 16565 from by decide +kernel]
  exact (good270.of_sub subA270).append gtA271

def tA269 : List ℕ := sA269 ++ tA270

theorem gtA269 : GoodL (ptsOf fA 16502 tA269) := by
  unfold tA269
  rw [ptsOf_append, show 16502 + (sA269).length = 16533 from by decide +kernel]
  exact (good269.of_sub subA269).append gtA270

def tA268 : List ℕ := sA268 ++ tA269

theorem gtA268 : GoodL (ptsOf fA 16470 tA268) := by
  unfold tA268
  rw [ptsOf_append, show 16470 + (sA268).length = 16502 from by decide +kernel]
  exact (good268.of_sub subA268).append gtA269

def tA267 : List ℕ := sA267 ++ tA268

theorem gtA267 : GoodL (ptsOf fA 16438 tA267) := by
  unfold tA267
  rw [ptsOf_append, show 16438 + (sA267).length = 16470 from by decide +kernel]
  exact (good267.of_sub subA267).append gtA268

def tA266 : List ℕ := sA266 ++ tA267

theorem gtA266 : GoodL (ptsOf fA 16406 tA266) := by
  unfold tA266
  rw [ptsOf_append, show 16406 + (sA266).length = 16438 from by decide +kernel]
  exact (good266.of_sub subA266).append gtA267

def tA265 : List ℕ := sA265 ++ tA266

theorem gtA265 : GoodL (ptsOf fA 16375 tA265) := by
  unfold tA265
  rw [ptsOf_append, show 16375 + (sA265).length = 16406 from by decide +kernel]
  exact (good265.of_sub subA265).append gtA266

def tA264 : List ℕ := sA264 ++ tA265

theorem gtA264 : GoodL (ptsOf fA 16343 tA264) := by
  unfold tA264
  rw [ptsOf_append, show 16343 + (sA264).length = 16375 from by decide +kernel]
  exact (good264.of_sub subA264).append gtA265

def tA263 : List ℕ := sA263 ++ tA264

theorem gtA263 : GoodL (ptsOf fA 16311 tA263) := by
  unfold tA263
  rw [ptsOf_append, show 16311 + (sA263).length = 16343 from by decide +kernel]
  exact (good263.of_sub subA263).append gtA264

def tA262 : List ℕ := sA262 ++ tA263

theorem gtA262 : GoodL (ptsOf fA 16278 tA262) := by
  unfold tA262
  rw [ptsOf_append, show 16278 + (sA262).length = 16311 from by decide +kernel]
  exact (good262.of_sub subA262).append gtA263

def tA261 : List ℕ := sA261 ++ tA262

theorem gtA261 : GoodL (ptsOf fA 16246 tA261) := by
  unfold tA261
  rw [ptsOf_append, show 16246 + (sA261).length = 16278 from by decide +kernel]
  exact (good261.of_sub subA261).append gtA262

def tA260 : List ℕ := sA260 ++ tA261

theorem gtA260 : GoodL (ptsOf fA 16214 tA260) := by
  unfold tA260
  rw [ptsOf_append, show 16214 + (sA260).length = 16246 from by decide +kernel]
  exact (good260.of_sub subA260).append gtA261

def tA259 : List ℕ := sA259 ++ tA260

theorem gtA259 : GoodL (ptsOf fA 16182 tA259) := by
  unfold tA259
  rw [ptsOf_append, show 16182 + (sA259).length = 16214 from by decide +kernel]
  exact (good259.of_sub subA259).append gtA260

def tA258 : List ℕ := sA258 ++ tA259

theorem gtA258 : GoodL (ptsOf fA 16150 tA258) := by
  unfold tA258
  rw [ptsOf_append, show 16150 + (sA258).length = 16182 from by decide +kernel]
  exact (good258.of_sub subA258).append gtA259

def tA257 : List ℕ := sA257 ++ tA258

theorem gtA257 : GoodL (ptsOf fA 16117 tA257) := by
  unfold tA257
  rw [ptsOf_append, show 16117 + (sA257).length = 16150 from by decide +kernel]
  exact (good257.of_sub subA257).append gtA258

def tA256 : List ℕ := sA256 ++ tA257

theorem gtA256 : GoodL (ptsOf fA 16085 tA256) := by
  unfold tA256
  rw [ptsOf_append, show 16085 + (sA256).length = 16117 from by decide +kernel]
  exact (good256.of_sub subA256).append gtA257

def tA255 : List ℕ := sA255 ++ tA256

theorem gtA255 : GoodL (ptsOf fA 16052 tA255) := by
  unfold tA255
  rw [ptsOf_append, show 16052 + (sA255).length = 16085 from by decide +kernel]
  exact (good255.of_sub subA255).append gtA256

def tA254 : List ℕ := sA254 ++ tA255

theorem gtA254 : GoodL (ptsOf fA 16020 tA254) := by
  unfold tA254
  rw [ptsOf_append, show 16020 + (sA254).length = 16052 from by decide +kernel]
  exact (good254.of_sub subA254).append gtA255

def tA253 : List ℕ := sA253 ++ tA254

theorem gtA253 : GoodL (ptsOf fA 15987 tA253) := by
  unfold tA253
  rw [ptsOf_append, show 15987 + (sA253).length = 16020 from by decide +kernel]
  exact (good253.of_sub subA253).append gtA254

def tA252 : List ℕ := sA252 ++ tA253

theorem gtA252 : GoodL (ptsOf fA 15954 tA252) := by
  unfold tA252
  rw [ptsOf_append, show 15954 + (sA252).length = 15987 from by decide +kernel]
  exact (good252.of_sub subA252).append gtA253

def tA251 : List ℕ := sA251 ++ tA252

theorem gtA251 : GoodL (ptsOf fA 15921 tA251) := by
  unfold tA251
  rw [ptsOf_append, show 15921 + (sA251).length = 15954 from by decide +kernel]
  exact (good251.of_sub subA251).append gtA252

def tA250 : List ℕ := sA250 ++ tA251

theorem gtA250 : GoodL (ptsOf fA 15889 tA250) := by
  unfold tA250
  rw [ptsOf_append, show 15889 + (sA250).length = 15921 from by decide +kernel]
  exact (good250.of_sub subA250).append gtA251

def tA249 : List ℕ := sA249 ++ tA250

theorem gtA249 : GoodL (ptsOf fA 15856 tA249) := by
  unfold tA249
  rw [ptsOf_append, show 15856 + (sA249).length = 15889 from by decide +kernel]
  exact (good249.of_sub subA249).append gtA250

def tA248 : List ℕ := sA248 ++ tA249

theorem gtA248 : GoodL (ptsOf fA 15823 tA248) := by
  unfold tA248
  rw [ptsOf_append, show 15823 + (sA248).length = 15856 from by decide +kernel]
  exact (good248.of_sub subA248).append gtA249

def tA247 : List ℕ := sA247 ++ tA248

theorem gtA247 : GoodL (ptsOf fA 15790 tA247) := by
  unfold tA247
  rw [ptsOf_append, show 15790 + (sA247).length = 15823 from by decide +kernel]
  exact (good247.of_sub subA247).append gtA248

def tA246 : List ℕ := sA246 ++ tA247

theorem gtA246 : GoodL (ptsOf fA 15756 tA246) := by
  unfold tA246
  rw [ptsOf_append, show 15756 + (sA246).length = 15790 from by decide +kernel]
  exact (good246.of_sub subA246).append gtA247

def tA245 : List ℕ := sA245 ++ tA246

theorem gtA245 : GoodL (ptsOf fA 15723 tA245) := by
  unfold tA245
  rw [ptsOf_append, show 15723 + (sA245).length = 15756 from by decide +kernel]
  exact (good245.of_sub subA245).append gtA246

def tA244 : List ℕ := sA244 ++ tA245

theorem gtA244 : GoodL (ptsOf fA 15690 tA244) := by
  unfold tA244
  rw [ptsOf_append, show 15690 + (sA244).length = 15723 from by decide +kernel]
  exact (good244.of_sub subA244).append gtA245

def tA243 : List ℕ := sA243 ++ tA244

theorem gtA243 : GoodL (ptsOf fA 15657 tA243) := by
  unfold tA243
  rw [ptsOf_append, show 15657 + (sA243).length = 15690 from by decide +kernel]
  exact (good243.of_sub subA243).append gtA244

def tA242 : List ℕ := sA242 ++ tA243

theorem gtA242 : GoodL (ptsOf fA 15623 tA242) := by
  unfold tA242
  rw [ptsOf_append, show 15623 + (sA242).length = 15657 from by decide +kernel]
  exact (good242.of_sub subA242).append gtA243

def tA241 : List ℕ := sA241 ++ tA242

theorem gtA241 : GoodL (ptsOf fA 15590 tA241) := by
  unfold tA241
  rw [ptsOf_append, show 15590 + (sA241).length = 15623 from by decide +kernel]
  exact (good241.of_sub subA241).append gtA242

def tA240 : List ℕ := sA240 ++ tA241

theorem gtA240 : GoodL (ptsOf fA 15556 tA240) := by
  unfold tA240
  rw [ptsOf_append, show 15556 + (sA240).length = 15590 from by decide +kernel]
  exact (good240.of_sub subA240).append gtA241

def tA239 : List ℕ := sA239 ++ tA240

theorem gtA239 : GoodL (ptsOf fA 15522 tA239) := by
  unfold tA239
  rw [ptsOf_append, show 15522 + (sA239).length = 15556 from by decide +kernel]
  exact (good239.of_sub subA239).append gtA240

def tA238 : List ℕ := sA238 ++ tA239

theorem gtA238 : GoodL (ptsOf fA 15489 tA238) := by
  unfold tA238
  rw [ptsOf_append, show 15489 + (sA238).length = 15522 from by decide +kernel]
  exact (good238.of_sub subA238).append gtA239

def tA237 : List ℕ := sA237 ++ tA238

theorem gtA237 : GoodL (ptsOf fA 15455 tA237) := by
  unfold tA237
  rw [ptsOf_append, show 15455 + (sA237).length = 15489 from by decide +kernel]
  exact (good237.of_sub subA237).append gtA238

def tA236 : List ℕ := sA236 ++ tA237

theorem gtA236 : GoodL (ptsOf fA 15421 tA236) := by
  unfold tA236
  rw [ptsOf_append, show 15421 + (sA236).length = 15455 from by decide +kernel]
  exact (good236.of_sub subA236).append gtA237

def tA235 : List ℕ := sA235 ++ tA236

theorem gtA235 : GoodL (ptsOf fA 15387 tA235) := by
  unfold tA235
  rw [ptsOf_append, show 15387 + (sA235).length = 15421 from by decide +kernel]
  exact (good235.of_sub subA235).append gtA236

def tA234 : List ℕ := sA234 ++ tA235

theorem gtA234 : GoodL (ptsOf fA 15353 tA234) := by
  unfold tA234
  rw [ptsOf_append, show 15353 + (sA234).length = 15387 from by decide +kernel]
  exact (good234.of_sub subA234).append gtA235

def tA233 : List ℕ := sA233 ++ tA234

theorem gtA233 : GoodL (ptsOf fA 15319 tA233) := by
  unfold tA233
  rw [ptsOf_append, show 15319 + (sA233).length = 15353 from by decide +kernel]
  exact (good233.of_sub subA233).append gtA234

def tA232 : List ℕ := sA232 ++ tA233

theorem gtA232 : GoodL (ptsOf fA 15285 tA232) := by
  unfold tA232
  rw [ptsOf_append, show 15285 + (sA232).length = 15319 from by decide +kernel]
  exact (good232.of_sub subA232).append gtA233

def tA231 : List ℕ := sA231 ++ tA232

theorem gtA231 : GoodL (ptsOf fA 15251 tA231) := by
  unfold tA231
  rw [ptsOf_append, show 15251 + (sA231).length = 15285 from by decide +kernel]
  exact (good231.of_sub subA231).append gtA232

def tA230 : List ℕ := sA230 ++ tA231

theorem gtA230 : GoodL (ptsOf fA 15216 tA230) := by
  unfold tA230
  rw [ptsOf_append, show 15216 + (sA230).length = 15251 from by decide +kernel]
  exact (good230.of_sub subA230).append gtA231

def tA229 : List ℕ := sA229 ++ tA230

theorem gtA229 : GoodL (ptsOf fA 15182 tA229) := by
  unfold tA229
  rw [ptsOf_append, show 15182 + (sA229).length = 15216 from by decide +kernel]
  exact (good229.of_sub subA229).append gtA230

def tA228 : List ℕ := sA228 ++ tA229

theorem gtA228 : GoodL (ptsOf fA 15147 tA228) := by
  unfold tA228
  rw [ptsOf_append, show 15147 + (sA228).length = 15182 from by decide +kernel]
  exact (good228.of_sub subA228).append gtA229

def tA227 : List ℕ := sA227 ++ tA228

theorem gtA227 : GoodL (ptsOf fA 15113 tA227) := by
  unfold tA227
  rw [ptsOf_append, show 15113 + (sA227).length = 15147 from by decide +kernel]
  exact (good227.of_sub subA227).append gtA228

def tA226 : List ℕ := sA226 ++ tA227

theorem gtA226 : GoodL (ptsOf fA 15078 tA226) := by
  unfold tA226
  rw [ptsOf_append, show 15078 + (sA226).length = 15113 from by decide +kernel]
  exact (good226.of_sub subA226).append gtA227

def tA225 : List ℕ := sA225 ++ tA226

theorem gtA225 : GoodL (ptsOf fA 15043 tA225) := by
  unfold tA225
  rw [ptsOf_append, show 15043 + (sA225).length = 15078 from by decide +kernel]
  exact (good225.of_sub subA225).append gtA226

def tA224 : List ℕ := sA224 ++ tA225

theorem gtA224 : GoodL (ptsOf fA 15008 tA224) := by
  unfold tA224
  rw [ptsOf_append, show 15008 + (sA224).length = 15043 from by decide +kernel]
  exact (good224.of_sub subA224).append gtA225

def tA223 : List ℕ := sA223 ++ tA224

theorem gtA223 : GoodL (ptsOf fA 14974 tA223) := by
  unfold tA223
  rw [ptsOf_append, show 14974 + (sA223).length = 15008 from by decide +kernel]
  exact (good223.of_sub subA223).append gtA224

def tA222 : List ℕ := sA222 ++ tA223

theorem gtA222 : GoodL (ptsOf fA 14939 tA222) := by
  unfold tA222
  rw [ptsOf_append, show 14939 + (sA222).length = 14974 from by decide +kernel]
  exact (good222.of_sub subA222).append gtA223

def tA221 : List ℕ := sA221 ++ tA222

theorem gtA221 : GoodL (ptsOf fA 14904 tA221) := by
  unfold tA221
  rw [ptsOf_append, show 14904 + (sA221).length = 14939 from by decide +kernel]
  exact (good221.of_sub subA221).append gtA222

def tA220 : List ℕ := sA220 ++ tA221

theorem gtA220 : GoodL (ptsOf fA 14869 tA220) := by
  unfold tA220
  rw [ptsOf_append, show 14869 + (sA220).length = 14904 from by decide +kernel]
  exact (good220.of_sub subA220).append gtA221

def tA219 : List ℕ := sA219 ++ tA220

theorem gtA219 : GoodL (ptsOf fA 14833 tA219) := by
  unfold tA219
  rw [ptsOf_append, show 14833 + (sA219).length = 14869 from by decide +kernel]
  exact (good219.of_sub subA219).append gtA220

def tA218 : List ℕ := sA218 ++ tA219

theorem gtA218 : GoodL (ptsOf fA 14798 tA218) := by
  unfold tA218
  rw [ptsOf_append, show 14798 + (sA218).length = 14833 from by decide +kernel]
  exact (good218.of_sub subA218).append gtA219

def tA217 : List ℕ := sA217 ++ tA218

theorem gtA217 : GoodL (ptsOf fA 14763 tA217) := by
  unfold tA217
  rw [ptsOf_append, show 14763 + (sA217).length = 14798 from by decide +kernel]
  exact (good217.of_sub subA217).append gtA218

def tA216 : List ℕ := sA216 ++ tA217

theorem gtA216 : GoodL (ptsOf fA 14727 tA216) := by
  unfold tA216
  rw [ptsOf_append, show 14727 + (sA216).length = 14763 from by decide +kernel]
  exact (good216.of_sub subA216).append gtA217

def tA215 : List ℕ := sA215 ++ tA216

theorem gtA215 : GoodL (ptsOf fA 14692 tA215) := by
  unfold tA215
  rw [ptsOf_append, show 14692 + (sA215).length = 14727 from by decide +kernel]
  exact (good215.of_sub subA215).append gtA216

def tA214 : List ℕ := sA214 ++ tA215

theorem gtA214 : GoodL (ptsOf fA 14656 tA214) := by
  unfold tA214
  rw [ptsOf_append, show 14656 + (sA214).length = 14692 from by decide +kernel]
  exact (good214.of_sub subA214).append gtA215

def tA213 : List ℕ := sA213 ++ tA214

theorem gtA213 : GoodL (ptsOf fA 14621 tA213) := by
  unfold tA213
  rw [ptsOf_append, show 14621 + (sA213).length = 14656 from by decide +kernel]
  exact (good213.of_sub subA213).append gtA214

def tA212 : List ℕ := sA212 ++ tA213

theorem gtA212 : GoodL (ptsOf fA 14585 tA212) := by
  unfold tA212
  rw [ptsOf_append, show 14585 + (sA212).length = 14621 from by decide +kernel]
  exact (good212.of_sub subA212).append gtA213

def tA211 : List ℕ := sA211 ++ tA212

theorem gtA211 : GoodL (ptsOf fA 14549 tA211) := by
  unfold tA211
  rw [ptsOf_append, show 14549 + (sA211).length = 14585 from by decide +kernel]
  exact (good211.of_sub subA211).append gtA212

def tA210 : List ℕ := sA210 ++ tA211

theorem gtA210 : GoodL (ptsOf fA 14513 tA210) := by
  unfold tA210
  rw [ptsOf_append, show 14513 + (sA210).length = 14549 from by decide +kernel]
  exact (good210.of_sub subA210).append gtA211

def tA209 : List ℕ := sA209 ++ tA210

theorem gtA209 : GoodL (ptsOf fA 14477 tA209) := by
  unfold tA209
  rw [ptsOf_append, show 14477 + (sA209).length = 14513 from by decide +kernel]
  exact (good209.of_sub subA209).append gtA210

def tA208 : List ℕ := sA208 ++ tA209

theorem gtA208 : GoodL (ptsOf fA 14441 tA208) := by
  unfold tA208
  rw [ptsOf_append, show 14441 + (sA208).length = 14477 from by decide +kernel]
  exact (good208.of_sub subA208).append gtA209

def tA207 : List ℕ := sA207 ++ tA208

theorem gtA207 : GoodL (ptsOf fA 14405 tA207) := by
  unfold tA207
  rw [ptsOf_append, show 14405 + (sA207).length = 14441 from by decide +kernel]
  exact (good207.of_sub subA207).append gtA208

def tA206 : List ℕ := sA206 ++ tA207

theorem gtA206 : GoodL (ptsOf fA 14368 tA206) := by
  unfold tA206
  rw [ptsOf_append, show 14368 + (sA206).length = 14405 from by decide +kernel]
  exact (good206.of_sub subA206).append gtA207

def tA205 : List ℕ := sA205 ++ tA206

theorem gtA205 : GoodL (ptsOf fA 14332 tA205) := by
  unfold tA205
  rw [ptsOf_append, show 14332 + (sA205).length = 14368 from by decide +kernel]
  exact (good205.of_sub subA205).append gtA206

def tA204 : List ℕ := sA204 ++ tA205

theorem gtA204 : GoodL (ptsOf fA 14295 tA204) := by
  unfold tA204
  rw [ptsOf_append, show 14295 + (sA204).length = 14332 from by decide +kernel]
  exact (good204.of_sub subA204).append gtA205

def tA203 : List ℕ := sA203 ++ tA204

theorem gtA203 : GoodL (ptsOf fA 14259 tA203) := by
  unfold tA203
  rw [ptsOf_append, show 14259 + (sA203).length = 14295 from by decide +kernel]
  exact (good203.of_sub subA203).append gtA204

def tA202 : List ℕ := sA202 ++ tA203

theorem gtA202 : GoodL (ptsOf fA 14222 tA202) := by
  unfold tA202
  rw [ptsOf_append, show 14222 + (sA202).length = 14259 from by decide +kernel]
  exact (good202.of_sub subA202).append gtA203

def tA201 : List ℕ := sA201 ++ tA202

theorem gtA201 : GoodL (ptsOf fA 14185 tA201) := by
  unfold tA201
  rw [ptsOf_append, show 14185 + (sA201).length = 14222 from by decide +kernel]
  exact (good201.of_sub subA201).append gtA202

def tA200 : List ℕ := sA200 ++ tA201

theorem gtA200 : GoodL (ptsOf fA 14148 tA200) := by
  unfold tA200
  rw [ptsOf_append, show 14148 + (sA200).length = 14185 from by decide +kernel]
  exact (good200.of_sub subA200).append gtA201

def tA199 : List ℕ := sA199 ++ tA200

theorem gtA199 : GoodL (ptsOf fA 14111 tA199) := by
  unfold tA199
  rw [ptsOf_append, show 14111 + (sA199).length = 14148 from by decide +kernel]
  exact (good199.of_sub subA199).append gtA200

def tA198 : List ℕ := sA198 ++ tA199

theorem gtA198 : GoodL (ptsOf fA 14074 tA198) := by
  unfold tA198
  rw [ptsOf_append, show 14074 + (sA198).length = 14111 from by decide +kernel]
  exact (good198.of_sub subA198).append gtA199

def tA197 : List ℕ := sA197 ++ tA198

theorem gtA197 : GoodL (ptsOf fA 14037 tA197) := by
  unfold tA197
  rw [ptsOf_append, show 14037 + (sA197).length = 14074 from by decide +kernel]
  exact (good197.of_sub subA197).append gtA198

def tA196 : List ℕ := sA196 ++ tA197

theorem gtA196 : GoodL (ptsOf fA 14000 tA196) := by
  unfold tA196
  rw [ptsOf_append, show 14000 + (sA196).length = 14037 from by decide +kernel]
  exact (good196.of_sub subA196).append gtA197

def tA195 : List ℕ := sA195 ++ tA196

theorem gtA195 : GoodL (ptsOf fA 13963 tA195) := by
  unfold tA195
  rw [ptsOf_append, show 13963 + (sA195).length = 14000 from by decide +kernel]
  exact (good195.of_sub subA195).append gtA196

def tA194 : List ℕ := sA194 ++ tA195

theorem gtA194 : GoodL (ptsOf fA 13925 tA194) := by
  unfold tA194
  rw [ptsOf_append, show 13925 + (sA194).length = 13963 from by decide +kernel]
  exact (good194.of_sub subA194).append gtA195

def tA193 : List ℕ := sA193 ++ tA194

theorem gtA193 : GoodL (ptsOf fA 13888 tA193) := by
  unfold tA193
  rw [ptsOf_append, show 13888 + (sA193).length = 13925 from by decide +kernel]
  exact (good193.of_sub subA193).append gtA194

def tA192 : List ℕ := sA192 ++ tA193

theorem gtA192 : GoodL (ptsOf fA 13850 tA192) := by
  unfold tA192
  rw [ptsOf_append, show 13850 + (sA192).length = 13888 from by decide +kernel]
  exact (good192.of_sub subA192).append gtA193

def tA191 : List ℕ := sA191 ++ tA192

theorem gtA191 : GoodL (ptsOf fA 13812 tA191) := by
  unfold tA191
  rw [ptsOf_append, show 13812 + (sA191).length = 13850 from by decide +kernel]
  exact (good191.of_sub subA191).append gtA192

def tA190 : List ℕ := sA190 ++ tA191

theorem gtA190 : GoodL (ptsOf fA 13774 tA190) := by
  unfold tA190
  rw [ptsOf_append, show 13774 + (sA190).length = 13812 from by decide +kernel]
  exact (good190.of_sub subA190).append gtA191

def tA189 : List ℕ := sA189 ++ tA190

theorem gtA189 : GoodL (ptsOf fA 13736 tA189) := by
  unfold tA189
  rw [ptsOf_append, show 13736 + (sA189).length = 13774 from by decide +kernel]
  exact (good189.of_sub subA189).append gtA190

def tA188 : List ℕ := sA188 ++ tA189

theorem gtA188 : GoodL (ptsOf fA 13698 tA188) := by
  unfold tA188
  rw [ptsOf_append, show 13698 + (sA188).length = 13736 from by decide +kernel]
  exact (good188.of_sub subA188).append gtA189

def tA187 : List ℕ := sA187 ++ tA188

theorem gtA187 : GoodL (ptsOf fA 13660 tA187) := by
  unfold tA187
  rw [ptsOf_append, show 13660 + (sA187).length = 13698 from by decide +kernel]
  exact (good187.of_sub subA187).append gtA188

def tA186 : List ℕ := sA186 ++ tA187

theorem gtA186 : GoodL (ptsOf fA 13622 tA186) := by
  unfold tA186
  rw [ptsOf_append, show 13622 + (sA186).length = 13660 from by decide +kernel]
  exact (good186.of_sub subA186).append gtA187

def tA185 : List ℕ := sA185 ++ tA186

theorem gtA185 : GoodL (ptsOf fA 13583 tA185) := by
  unfold tA185
  rw [ptsOf_append, show 13583 + (sA185).length = 13622 from by decide +kernel]
  exact (good185.of_sub subA185).append gtA186

def tA184 : List ℕ := sA184 ++ tA185

theorem gtA184 : GoodL (ptsOf fA 13545 tA184) := by
  unfold tA184
  rw [ptsOf_append, show 13545 + (sA184).length = 13583 from by decide +kernel]
  exact (good184.of_sub subA184).append gtA185

def tA183 : List ℕ := sA183 ++ tA184

theorem gtA183 : GoodL (ptsOf fA 13506 tA183) := by
  unfold tA183
  rw [ptsOf_append, show 13506 + (sA183).length = 13545 from by decide +kernel]
  exact (good183.of_sub subA183).append gtA184

def tA182 : List ℕ := sA182 ++ tA183

theorem gtA182 : GoodL (ptsOf fA 13467 tA182) := by
  unfold tA182
  rw [ptsOf_append, show 13467 + (sA182).length = 13506 from by decide +kernel]
  exact (good182.of_sub subA182).append gtA183

def tA181 : List ℕ := sA181 ++ tA182

theorem gtA181 : GoodL (ptsOf fA 13429 tA181) := by
  unfold tA181
  rw [ptsOf_append, show 13429 + (sA181).length = 13467 from by decide +kernel]
  exact (good181.of_sub subA181).append gtA182

def tA180 : List ℕ := sA180 ++ tA181

theorem gtA180 : GoodL (ptsOf fA 13390 tA180) := by
  unfold tA180
  rw [ptsOf_append, show 13390 + (sA180).length = 13429 from by decide +kernel]
  exact (good180.of_sub subA180).append gtA181

def tA179 : List ℕ := sA179 ++ tA180

theorem gtA179 : GoodL (ptsOf fA 13351 tA179) := by
  unfold tA179
  rw [ptsOf_append, show 13351 + (sA179).length = 13390 from by decide +kernel]
  exact (good179.of_sub subA179).append gtA180

def tA178 : List ℕ := sA178 ++ tA179

theorem gtA178 : GoodL (ptsOf fA 13311 tA178) := by
  unfold tA178
  rw [ptsOf_append, show 13311 + (sA178).length = 13351 from by decide +kernel]
  exact (good178.of_sub subA178).append gtA179

def tA177 : List ℕ := sA177 ++ tA178

theorem gtA177 : GoodL (ptsOf fA 13272 tA177) := by
  unfold tA177
  rw [ptsOf_append, show 13272 + (sA177).length = 13311 from by decide +kernel]
  exact (good177.of_sub subA177).append gtA178

def tA176 : List ℕ := sA176 ++ tA177

theorem gtA176 : GoodL (ptsOf fA 13232 tA176) := by
  unfold tA176
  rw [ptsOf_append, show 13232 + (sA176).length = 13272 from by decide +kernel]
  exact (good176.of_sub subA176).append gtA177

def tA175 : List ℕ := sA175 ++ tA176

theorem gtA175 : GoodL (ptsOf fA 13193 tA175) := by
  unfold tA175
  rw [ptsOf_append, show 13193 + (sA175).length = 13232 from by decide +kernel]
  exact (good175.of_sub subA175).append gtA176

def tA174 : List ℕ := sA174 ++ tA175

theorem gtA174 : GoodL (ptsOf fA 13153 tA174) := by
  unfold tA174
  rw [ptsOf_append, show 13153 + (sA174).length = 13193 from by decide +kernel]
  exact (good174.of_sub subA174).append gtA175

def tA173 : List ℕ := sA173 ++ tA174

theorem gtA173 : GoodL (ptsOf fA 13114 tA173) := by
  unfold tA173
  rw [ptsOf_append, show 13114 + (sA173).length = 13153 from by decide +kernel]
  exact (good173.of_sub subA173).append gtA174

def tA172 : List ℕ := sA172 ++ tA173

theorem gtA172 : GoodL (ptsOf fA 13074 tA172) := by
  unfold tA172
  rw [ptsOf_append, show 13074 + (sA172).length = 13114 from by decide +kernel]
  exact (good172.of_sub subA172).append gtA173

def tA171 : List ℕ := sA171 ++ tA172

theorem gtA171 : GoodL (ptsOf fA 13034 tA171) := by
  unfold tA171
  rw [ptsOf_append, show 13034 + (sA171).length = 13074 from by decide +kernel]
  exact (good171.of_sub subA171).append gtA172

def tA170 : List ℕ := sA170 ++ tA171

theorem gtA170 : GoodL (ptsOf fA 12994 tA170) := by
  unfold tA170
  rw [ptsOf_append, show 12994 + (sA170).length = 13034 from by decide +kernel]
  exact (good170.of_sub subA170).append gtA171

def tA169 : List ℕ := sA169 ++ tA170

theorem gtA169 : GoodL (ptsOf fA 12953 tA169) := by
  unfold tA169
  rw [ptsOf_append, show 12953 + (sA169).length = 12994 from by decide +kernel]
  exact (good169.of_sub subA169).append gtA170

def tA168 : List ℕ := sA168 ++ tA169

theorem gtA168 : GoodL (ptsOf fA 12913 tA168) := by
  unfold tA168
  rw [ptsOf_append, show 12913 + (sA168).length = 12953 from by decide +kernel]
  exact (good168.of_sub subA168).append gtA169

def tA167 : List ℕ := sA167 ++ tA168

theorem gtA167 : GoodL (ptsOf fA 12872 tA167) := by
  unfold tA167
  rw [ptsOf_append, show 12872 + (sA167).length = 12913 from by decide +kernel]
  exact (good167.of_sub subA167).append gtA168

def tA166 : List ℕ := sA166 ++ tA167

theorem gtA166 : GoodL (ptsOf fA 12832 tA166) := by
  unfold tA166
  rw [ptsOf_append, show 12832 + (sA166).length = 12872 from by decide +kernel]
  exact (good166.of_sub subA166).append gtA167

def tA165 : List ℕ := sA165 ++ tA166

theorem gtA165 : GoodL (ptsOf fA 12791 tA165) := by
  unfold tA165
  rw [ptsOf_append, show 12791 + (sA165).length = 12832 from by decide +kernel]
  exact (good165.of_sub subA165).append gtA166

def tA164 : List ℕ := sA164 ++ tA165

theorem gtA164 : GoodL (ptsOf fA 12750 tA164) := by
  unfold tA164
  rw [ptsOf_append, show 12750 + (sA164).length = 12791 from by decide +kernel]
  exact (good164.of_sub subA164).append gtA165

def tA163 : List ℕ := sA163 ++ tA164

theorem gtA163 : GoodL (ptsOf fA 12709 tA163) := by
  unfold tA163
  rw [ptsOf_append, show 12709 + (sA163).length = 12750 from by decide +kernel]
  exact (good163.of_sub subA163).append gtA164

def tA162 : List ℕ := sA162 ++ tA163

theorem gtA162 : GoodL (ptsOf fA 12668 tA162) := by
  unfold tA162
  rw [ptsOf_append, show 12668 + (sA162).length = 12709 from by decide +kernel]
  exact (good162.of_sub subA162).append gtA163

def tA161 : List ℕ := sA161 ++ tA162

theorem gtA161 : GoodL (ptsOf fA 12627 tA161) := by
  unfold tA161
  rw [ptsOf_append, show 12627 + (sA161).length = 12668 from by decide +kernel]
  exact (good161.of_sub subA161).append gtA162

def tA160 : List ℕ := sA160 ++ tA161

theorem gtA160 : GoodL (ptsOf fA 12585 tA160) := by
  unfold tA160
  rw [ptsOf_append, show 12585 + (sA160).length = 12627 from by decide +kernel]
  exact (good160.of_sub subA160).append gtA161

def tA159 : List ℕ := sA159 ++ tA160

theorem gtA159 : GoodL (ptsOf fA 12544 tA159) := by
  unfold tA159
  rw [ptsOf_append, show 12544 + (sA159).length = 12585 from by decide +kernel]
  exact (good159.of_sub subA159).append gtA160

def tA158 : List ℕ := sA158 ++ tA159

theorem gtA158 : GoodL (ptsOf fA 12502 tA158) := by
  unfold tA158
  rw [ptsOf_append, show 12502 + (sA158).length = 12544 from by decide +kernel]
  exact (good158.of_sub subA158).append gtA159

def tA157 : List ℕ := sA157 ++ tA158

theorem gtA157 : GoodL (ptsOf fA 12460 tA157) := by
  unfold tA157
  rw [ptsOf_append, show 12460 + (sA157).length = 12502 from by decide +kernel]
  exact (good157.of_sub subA157).append gtA158

def tA156 : List ℕ := sA156 ++ tA157

theorem gtA156 : GoodL (ptsOf fA 12418 tA156) := by
  unfold tA156
  rw [ptsOf_append, show 12418 + (sA156).length = 12460 from by decide +kernel]
  exact (good156.of_sub subA156).append gtA157

def tA155 : List ℕ := sA155 ++ tA156

theorem gtA155 : GoodL (ptsOf fA 12376 tA155) := by
  unfold tA155
  rw [ptsOf_append, show 12376 + (sA155).length = 12418 from by decide +kernel]
  exact (good155.of_sub subA155).append gtA156

def tA154 : List ℕ := sA154 ++ tA155

theorem gtA154 : GoodL (ptsOf fA 12333 tA154) := by
  unfold tA154
  rw [ptsOf_append, show 12333 + (sA154).length = 12376 from by decide +kernel]
  exact (good154.of_sub subA154).append gtA155

def tA153 : List ℕ := sA153 ++ tA154

theorem gtA153 : GoodL (ptsOf fA 12291 tA153) := by
  unfold tA153
  rw [ptsOf_append, show 12291 + (sA153).length = 12333 from by decide +kernel]
  exact (good153.of_sub subA153).append gtA154

def tA152 : List ℕ := sA152 ++ tA153

theorem gtA152 : GoodL (ptsOf fA 12248 tA152) := by
  unfold tA152
  rw [ptsOf_append, show 12248 + (sA152).length = 12291 from by decide +kernel]
  exact (good152.of_sub subA152).append gtA153

def tA151 : List ℕ := sA151 ++ tA152

theorem gtA151 : GoodL (ptsOf fA 12206 tA151) := by
  unfold tA151
  rw [ptsOf_append, show 12206 + (sA151).length = 12248 from by decide +kernel]
  exact (good151.of_sub subA151).append gtA152

def tA150 : List ℕ := sA150 ++ tA151

theorem gtA150 : GoodL (ptsOf fA 12163 tA150) := by
  unfold tA150
  rw [ptsOf_append, show 12163 + (sA150).length = 12206 from by decide +kernel]
  exact (good150.of_sub subA150).append gtA151

def tA149 : List ℕ := sA149 ++ tA150

theorem gtA149 : GoodL (ptsOf fA 12120 tA149) := by
  unfold tA149
  rw [ptsOf_append, show 12120 + (sA149).length = 12163 from by decide +kernel]
  exact (good149.of_sub subA149).append gtA150

def tA148 : List ℕ := sA148 ++ tA149

theorem gtA148 : GoodL (ptsOf fA 12076 tA148) := by
  unfold tA148
  rw [ptsOf_append, show 12076 + (sA148).length = 12120 from by decide +kernel]
  exact (good148.of_sub subA148).append gtA149

def tA147 : List ℕ := sA147 ++ tA148

theorem gtA147 : GoodL (ptsOf fA 12033 tA147) := by
  unfold tA147
  rw [ptsOf_append, show 12033 + (sA147).length = 12076 from by decide +kernel]
  exact (good147.of_sub subA147).append gtA148

def tA146 : List ℕ := sA146 ++ tA147

theorem gtA146 : GoodL (ptsOf fA 11990 tA146) := by
  unfold tA146
  rw [ptsOf_append, show 11990 + (sA146).length = 12033 from by decide +kernel]
  exact (good146.of_sub subA146).append gtA147

def tA145 : List ℕ := sA145 ++ tA146

theorem gtA145 : GoodL (ptsOf fA 11946 tA145) := by
  unfold tA145
  rw [ptsOf_append, show 11946 + (sA145).length = 11990 from by decide +kernel]
  exact (good145.of_sub subA145).append gtA146

def tA144 : List ℕ := sA144 ++ tA145

theorem gtA144 : GoodL (ptsOf fA 11902 tA144) := by
  unfold tA144
  rw [ptsOf_append, show 11902 + (sA144).length = 11946 from by decide +kernel]
  exact (good144.of_sub subA144).append gtA145

def tA143 : List ℕ := sA143 ++ tA144

theorem gtA143 : GoodL (ptsOf fA 11858 tA143) := by
  unfold tA143
  rw [ptsOf_append, show 11858 + (sA143).length = 11902 from by decide +kernel]
  exact (good143.of_sub subA143).append gtA144

def tA142 : List ℕ := sA142 ++ tA143

theorem gtA142 : GoodL (ptsOf fA 11814 tA142) := by
  unfold tA142
  rw [ptsOf_append, show 11814 + (sA142).length = 11858 from by decide +kernel]
  exact (good142.of_sub subA142).append gtA143

def tA141 : List ℕ := sA141 ++ tA142

theorem gtA141 : GoodL (ptsOf fA 11770 tA141) := by
  unfold tA141
  rw [ptsOf_append, show 11770 + (sA141).length = 11814 from by decide +kernel]
  exact (good141.of_sub subA141).append gtA142

def tA140 : List ℕ := sA140 ++ tA141

theorem gtA140 : GoodL (ptsOf fA 11726 tA140) := by
  unfold tA140
  rw [ptsOf_append, show 11726 + (sA140).length = 11770 from by decide +kernel]
  exact (good140.of_sub subA140).append gtA141

def tA139 : List ℕ := sA139 ++ tA140

theorem gtA139 : GoodL (ptsOf fA 11681 tA139) := by
  unfold tA139
  rw [ptsOf_append, show 11681 + (sA139).length = 11726 from by decide +kernel]
  exact (good139.of_sub subA139).append gtA140

def tA138 : List ℕ := sA138 ++ tA139

theorem gtA138 : GoodL (ptsOf fA 11636 tA138) := by
  unfold tA138
  rw [ptsOf_append, show 11636 + (sA138).length = 11681 from by decide +kernel]
  exact (good138.of_sub subA138).append gtA139

def tA137 : List ℕ := sA137 ++ tA138

theorem gtA137 : GoodL (ptsOf fA 11591 tA137) := by
  unfold tA137
  rw [ptsOf_append, show 11591 + (sA137).length = 11636 from by decide +kernel]
  exact (good137.of_sub subA137).append gtA138

def tA136 : List ℕ := sA136 ++ tA137

theorem gtA136 : GoodL (ptsOf fA 11546 tA136) := by
  unfold tA136
  rw [ptsOf_append, show 11546 + (sA136).length = 11591 from by decide +kernel]
  exact (good136.of_sub subA136).append gtA137

def tA135 : List ℕ := sA135 ++ tA136

theorem gtA135 : GoodL (ptsOf fA 11501 tA135) := by
  unfold tA135
  rw [ptsOf_append, show 11501 + (sA135).length = 11546 from by decide +kernel]
  exact (good135.of_sub subA135).append gtA136

def tA134 : List ℕ := sA134 ++ tA135

theorem gtA134 : GoodL (ptsOf fA 11455 tA134) := by
  unfold tA134
  rw [ptsOf_append, show 11455 + (sA134).length = 11501 from by decide +kernel]
  exact (good134.of_sub subA134).append gtA135

def tA133 : List ℕ := sA133 ++ tA134

theorem gtA133 : GoodL (ptsOf fA 11409 tA133) := by
  unfold tA133
  rw [ptsOf_append, show 11409 + (sA133).length = 11455 from by decide +kernel]
  exact (good133.of_sub subA133).append gtA134

def tA132 : List ℕ := sA132 ++ tA133

theorem gtA132 : GoodL (ptsOf fA 11363 tA132) := by
  unfold tA132
  rw [ptsOf_append, show 11363 + (sA132).length = 11409 from by decide +kernel]
  exact (good132.of_sub subA132).append gtA133

def tA131 : List ℕ := sA131 ++ tA132

theorem gtA131 : GoodL (ptsOf fA 11317 tA131) := by
  unfold tA131
  rw [ptsOf_append, show 11317 + (sA131).length = 11363 from by decide +kernel]
  exact (good131.of_sub subA131).append gtA132

def tA130 : List ℕ := sA130 ++ tA131

theorem gtA130 : GoodL (ptsOf fA 11271 tA130) := by
  unfold tA130
  rw [ptsOf_append, show 11271 + (sA130).length = 11317 from by decide +kernel]
  exact (good130.of_sub subA130).append gtA131

def tA129 : List ℕ := sA129 ++ tA130

theorem gtA129 : GoodL (ptsOf fA 11225 tA129) := by
  unfold tA129
  rw [ptsOf_append, show 11225 + (sA129).length = 11271 from by decide +kernel]
  exact (good129.of_sub subA129).append gtA130

def tA128 : List ℕ := sA128 ++ tA129

theorem gtA128 : GoodL (ptsOf fA 11178 tA128) := by
  unfold tA128
  rw [ptsOf_append, show 11178 + (sA128).length = 11225 from by decide +kernel]
  exact (good128.of_sub subA128).append gtA129

def tA127 : List ℕ := sA127 ++ tA128

theorem gtA127 : GoodL (ptsOf fA 11131 tA127) := by
  unfold tA127
  rw [ptsOf_append, show 11131 + (sA127).length = 11178 from by decide +kernel]
  exact (good127.of_sub subA127).append gtA128

def tA126 : List ℕ := sA126 ++ tA127

theorem gtA126 : GoodL (ptsOf fA 11084 tA126) := by
  unfold tA126
  rw [ptsOf_append, show 11084 + (sA126).length = 11131 from by decide +kernel]
  exact (good126.of_sub subA126).append gtA127

def tA125 : List ℕ := sA125 ++ tA126

theorem gtA125 : GoodL (ptsOf fA 11037 tA125) := by
  unfold tA125
  rw [ptsOf_append, show 11037 + (sA125).length = 11084 from by decide +kernel]
  exact (good125.of_sub subA125).append gtA126

def tA124 : List ℕ := sA124 ++ tA125

theorem gtA124 : GoodL (ptsOf fA 10990 tA124) := by
  unfold tA124
  rw [ptsOf_append, show 10990 + (sA124).length = 11037 from by decide +kernel]
  exact (good124.of_sub subA124).append gtA125

def tA123 : List ℕ := sA123 ++ tA124

theorem gtA123 : GoodL (ptsOf fA 10942 tA123) := by
  unfold tA123
  rw [ptsOf_append, show 10942 + (sA123).length = 10990 from by decide +kernel]
  exact (good123.of_sub subA123).append gtA124

def tA122 : List ℕ := sA122 ++ tA123

theorem gtA122 : GoodL (ptsOf fA 10894 tA122) := by
  unfold tA122
  rw [ptsOf_append, show 10894 + (sA122).length = 10942 from by decide +kernel]
  exact (good122.of_sub subA122).append gtA123

def tA121 : List ℕ := sA121 ++ tA122

theorem gtA121 : GoodL (ptsOf fA 10846 tA121) := by
  unfold tA121
  rw [ptsOf_append, show 10846 + (sA121).length = 10894 from by decide +kernel]
  exact (good121.of_sub subA121).append gtA122

def tA120 : List ℕ := sA120 ++ tA121

theorem gtA120 : GoodL (ptsOf fA 10798 tA120) := by
  unfold tA120
  rw [ptsOf_append, show 10798 + (sA120).length = 10846 from by decide +kernel]
  exact (good120.of_sub subA120).append gtA121

def tA119 : List ℕ := sA119 ++ tA120

theorem gtA119 : GoodL (ptsOf fA 10749 tA119) := by
  unfold tA119
  rw [ptsOf_append, show 10749 + (sA119).length = 10798 from by decide +kernel]
  exact (good119.of_sub subA119).append gtA120

def tA118 : List ℕ := sA118 ++ tA119

theorem gtA118 : GoodL (ptsOf fA 10701 tA118) := by
  unfold tA118
  rw [ptsOf_append, show 10701 + (sA118).length = 10749 from by decide +kernel]
  exact (good118.of_sub subA118).append gtA119

def tA117 : List ℕ := sA117 ++ tA118

theorem gtA117 : GoodL (ptsOf fA 10652 tA117) := by
  unfold tA117
  rw [ptsOf_append, show 10652 + (sA117).length = 10701 from by decide +kernel]
  exact (good117.of_sub subA117).append gtA118

def tA116 : List ℕ := sA116 ++ tA117

theorem gtA116 : GoodL (ptsOf fA 10603 tA116) := by
  unfold tA116
  rw [ptsOf_append, show 10603 + (sA116).length = 10652 from by decide +kernel]
  exact (good116.of_sub subA116).append gtA117

def tA115 : List ℕ := sA115 ++ tA116

theorem gtA115 : GoodL (ptsOf fA 10553 tA115) := by
  unfold tA115
  rw [ptsOf_append, show 10553 + (sA115).length = 10603 from by decide +kernel]
  exact (good115.of_sub subA115).append gtA116

def tA114 : List ℕ := sA114 ++ tA115

theorem gtA114 : GoodL (ptsOf fA 10504 tA114) := by
  unfold tA114
  rw [ptsOf_append, show 10504 + (sA114).length = 10553 from by decide +kernel]
  exact (good114.of_sub subA114).append gtA115

def tA113 : List ℕ := sA113 ++ tA114

theorem gtA113 : GoodL (ptsOf fA 10454 tA113) := by
  unfold tA113
  rw [ptsOf_append, show 10454 + (sA113).length = 10504 from by decide +kernel]
  exact (good113.of_sub subA113).append gtA114

def tA112 : List ℕ := sA112 ++ tA113

theorem gtA112 : GoodL (ptsOf fA 10404 tA112) := by
  unfold tA112
  rw [ptsOf_append, show 10404 + (sA112).length = 10454 from by decide +kernel]
  exact (good112.of_sub subA112).append gtA113

def tA111 : List ℕ := sA111 ++ tA112

theorem gtA111 : GoodL (ptsOf fA 10353 tA111) := by
  unfold tA111
  rw [ptsOf_append, show 10353 + (sA111).length = 10404 from by decide +kernel]
  exact (good111.of_sub subA111).append gtA112

def tA110 : List ℕ := sA110 ++ tA111

theorem gtA110 : GoodL (ptsOf fA 10303 tA110) := by
  unfold tA110
  rw [ptsOf_append, show 10303 + (sA110).length = 10353 from by decide +kernel]
  exact (good110.of_sub subA110).append gtA111

def tA109 : List ℕ := sA109 ++ tA110

theorem gtA109 : GoodL (ptsOf fA 10252 tA109) := by
  unfold tA109
  rw [ptsOf_append, show 10252 + (sA109).length = 10303 from by decide +kernel]
  exact (good109.of_sub subA109).append gtA110

def tA108 : List ℕ := sA108 ++ tA109

theorem gtA108 : GoodL (ptsOf fA 10201 tA108) := by
  unfold tA108
  rw [ptsOf_append, show 10201 + (sA108).length = 10252 from by decide +kernel]
  exact (good108.of_sub subA108).append gtA109

def tA107 : List ℕ := sA107 ++ tA108

theorem gtA107 : GoodL (ptsOf fA 10150 tA107) := by
  unfold tA107
  rw [ptsOf_append, show 10150 + (sA107).length = 10201 from by decide +kernel]
  exact (good107.of_sub subA107).append gtA108

def tA106 : List ℕ := sA106 ++ tA107

theorem gtA106 : GoodL (ptsOf fA 10098 tA106) := by
  unfold tA106
  rw [ptsOf_append, show 10098 + (sA106).length = 10150 from by decide +kernel]
  exact (good106.of_sub subA106).append gtA107

def tA105 : List ℕ := sA105 ++ tA106

theorem gtA105 : GoodL (ptsOf fA 10046 tA105) := by
  unfold tA105
  rw [ptsOf_append, show 10046 + (sA105).length = 10098 from by decide +kernel]
  exact (good105.of_sub subA105).append gtA106

def tA104 : List ℕ := sA104 ++ tA105

theorem gtA104 : GoodL (ptsOf fA 9994 tA104) := by
  unfold tA104
  rw [ptsOf_append, show 9994 + (sA104).length = 10046 from by decide +kernel]
  exact (good104.of_sub subA104).append gtA105

def tA103 : List ℕ := sA103 ++ tA104

theorem gtA103 : GoodL (ptsOf fA 9941 tA103) := by
  unfold tA103
  rw [ptsOf_append, show 9941 + (sA103).length = 9994 from by decide +kernel]
  exact (good103.of_sub subA103).append gtA104

def tA102 : List ℕ := sA102 ++ tA103

theorem gtA102 : GoodL (ptsOf fA 9889 tA102) := by
  unfold tA102
  rw [ptsOf_append, show 9889 + (sA102).length = 9941 from by decide +kernel]
  exact (good102.of_sub subA102).append gtA103

def tA101 : List ℕ := sA101 ++ tA102

theorem gtA101 : GoodL (ptsOf fA 9836 tA101) := by
  unfold tA101
  rw [ptsOf_append, show 9836 + (sA101).length = 9889 from by decide +kernel]
  exact (good101.of_sub subA101).append gtA102

def tA100 : List ℕ := sA100 ++ tA101

theorem gtA100 : GoodL (ptsOf fA 9782 tA100) := by
  unfold tA100
  rw [ptsOf_append, show 9782 + (sA100).length = 9836 from by decide +kernel]
  exact (good100.of_sub subA100).append gtA101

def tA99 : List ℕ := sA99 ++ tA100

theorem gtA99 : GoodL (ptsOf fA 9729 tA99) := by
  unfold tA99
  rw [ptsOf_append, show 9729 + (sA99).length = 9782 from by decide +kernel]
  exact (good99.of_sub subA99).append gtA100

def tA98 : List ℕ := sA98 ++ tA99

theorem gtA98 : GoodL (ptsOf fA 9675 tA98) := by
  unfold tA98
  rw [ptsOf_append, show 9675 + (sA98).length = 9729 from by decide +kernel]
  exact (good98.of_sub subA98).append gtA99

def tA97 : List ℕ := sA97 ++ tA98

theorem gtA97 : GoodL (ptsOf fA 9621 tA97) := by
  unfold tA97
  rw [ptsOf_append, show 9621 + (sA97).length = 9675 from by decide +kernel]
  exact (good97.of_sub subA97).append gtA98

def tA96 : List ℕ := sA96 ++ tA97

theorem gtA96 : GoodL (ptsOf fA 9566 tA96) := by
  unfold tA96
  rw [ptsOf_append, show 9566 + (sA96).length = 9621 from by decide +kernel]
  exact (good96.of_sub subA96).append gtA97

def tA95 : List ℕ := sA95 ++ tA96

theorem gtA95 : GoodL (ptsOf fA 9512 tA95) := by
  unfold tA95
  rw [ptsOf_append, show 9512 + (sA95).length = 9566 from by decide +kernel]
  exact (good95.of_sub subA95).append gtA96

def tA94 : List ℕ := sA94 ++ tA95

theorem gtA94 : GoodL (ptsOf fA 9457 tA94) := by
  unfold tA94
  rw [ptsOf_append, show 9457 + (sA94).length = 9512 from by decide +kernel]
  exact (good94.of_sub subA94).append gtA95

def tA93 : List ℕ := sA93 ++ tA94

theorem gtA93 : GoodL (ptsOf fA 9401 tA93) := by
  unfold tA93
  rw [ptsOf_append, show 9401 + (sA93).length = 9457 from by decide +kernel]
  exact (good93.of_sub subA93).append gtA94

def tA92 : List ℕ := sA92 ++ tA93

theorem gtA92 : GoodL (ptsOf fA 9345 tA92) := by
  unfold tA92
  rw [ptsOf_append, show 9345 + (sA92).length = 9401 from by decide +kernel]
  exact (good92.of_sub subA92).append gtA93

def tA91 : List ℕ := sA91 ++ tA92

theorem gtA91 : GoodL (ptsOf fA 9289 tA91) := by
  unfold tA91
  rw [ptsOf_append, show 9289 + (sA91).length = 9345 from by decide +kernel]
  exact (good91.of_sub subA91).append gtA92

def tA90 : List ℕ := sA90 ++ tA91

theorem gtA90 : GoodL (ptsOf fA 9233 tA90) := by
  unfold tA90
  rw [ptsOf_append, show 9233 + (sA90).length = 9289 from by decide +kernel]
  exact (good90.of_sub subA90).append gtA91

def tA89 : List ℕ := sA89 ++ tA90

theorem gtA89 : GoodL (ptsOf fA 9176 tA89) := by
  unfold tA89
  rw [ptsOf_append, show 9176 + (sA89).length = 9233 from by decide +kernel]
  exact (good89.of_sub subA89).append gtA90

def tA88 : List ℕ := sA88 ++ tA89

theorem gtA88 : GoodL (ptsOf fA 9119 tA88) := by
  unfold tA88
  rw [ptsOf_append, show 9119 + (sA88).length = 9176 from by decide +kernel]
  exact (good88.of_sub subA88).append gtA89

def tA87 : List ℕ := sA87 ++ tA88

theorem gtA87 : GoodL (ptsOf fA 9062 tA87) := by
  unfold tA87
  rw [ptsOf_append, show 9062 + (sA87).length = 9119 from by decide +kernel]
  exact (good87.of_sub subA87).append gtA88

def tA86 : List ℕ := sA86 ++ tA87

theorem gtA86 : GoodL (ptsOf fA 9004 tA86) := by
  unfold tA86
  rw [ptsOf_append, show 9004 + (sA86).length = 9062 from by decide +kernel]
  exact (good86.of_sub subA86).append gtA87

def tA85 : List ℕ := sA85 ++ tA86

theorem gtA85 : GoodL (ptsOf fA 8946 tA85) := by
  unfold tA85
  rw [ptsOf_append, show 8946 + (sA85).length = 9004 from by decide +kernel]
  exact (good85.of_sub subA85).append gtA86

def tA84 : List ℕ := sA84 ++ tA85

theorem gtA84 : GoodL (ptsOf fA 8887 tA84) := by
  unfold tA84
  rw [ptsOf_append, show 8887 + (sA84).length = 8946 from by decide +kernel]
  exact (good84.of_sub subA84).append gtA85

def tA83 : List ℕ := sA83 ++ tA84

theorem gtA83 : GoodL (ptsOf fA 8828 tA83) := by
  unfold tA83
  rw [ptsOf_append, show 8828 + (sA83).length = 8887 from by decide +kernel]
  exact (good83.of_sub subA83).append gtA84

def tA82 : List ℕ := sA82 ++ tA83

theorem gtA82 : GoodL (ptsOf fA 8769 tA82) := by
  unfold tA82
  rw [ptsOf_append, show 8769 + (sA82).length = 8828 from by decide +kernel]
  exact (good82.of_sub subA82).append gtA83

def tA81 : List ℕ := sA81 ++ tA82

theorem gtA81 : GoodL (ptsOf fA 8709 tA81) := by
  unfold tA81
  rw [ptsOf_append, show 8709 + (sA81).length = 8769 from by decide +kernel]
  exact (good81.of_sub subA81).append gtA82

def tA80 : List ℕ := sA80 ++ tA81

theorem gtA80 : GoodL (ptsOf fA 8649 tA80) := by
  unfold tA80
  rw [ptsOf_append, show 8649 + (sA80).length = 8709 from by decide +kernel]
  exact (good80.of_sub subA80).append gtA81

def tA79 : List ℕ := sA79 ++ tA80

theorem gtA79 : GoodL (ptsOf fA 8588 tA79) := by
  unfold tA79
  rw [ptsOf_append, show 8588 + (sA79).length = 8649 from by decide +kernel]
  exact (good79.of_sub subA79).append gtA80

def tA78 : List ℕ := sA78 ++ tA79

theorem gtA78 : GoodL (ptsOf fA 8527 tA78) := by
  unfold tA78
  rw [ptsOf_append, show 8527 + (sA78).length = 8588 from by decide +kernel]
  exact (good78.of_sub subA78).append gtA79

def tA77 : List ℕ := sA77 ++ tA78

theorem gtA77 : GoodL (ptsOf fA 8466 tA77) := by
  unfold tA77
  rw [ptsOf_append, show 8466 + (sA77).length = 8527 from by decide +kernel]
  exact (good77.of_sub subA77).append gtA78

def tA76 : List ℕ := sA76 ++ tA77

theorem gtA76 : GoodL (ptsOf fA 8404 tA76) := by
  unfold tA76
  rw [ptsOf_append, show 8404 + (sA76).length = 8466 from by decide +kernel]
  exact (good76.of_sub subA76).append gtA77

def tA75 : List ℕ := sA75 ++ tA76

theorem gtA75 : GoodL (ptsOf fA 8341 tA75) := by
  unfold tA75
  rw [ptsOf_append, show 8341 + (sA75).length = 8404 from by decide +kernel]
  exact (good75.of_sub subA75).append gtA76

def tA74 : List ℕ := sA74 ++ tA75

theorem gtA74 : GoodL (ptsOf fA 8278 tA74) := by
  unfold tA74
  rw [ptsOf_append, show 8278 + (sA74).length = 8341 from by decide +kernel]
  exact (good74.of_sub subA74).append gtA75

def tA73 : List ℕ := sA73 ++ tA74

theorem gtA73 : GoodL (ptsOf fA 8215 tA73) := by
  unfold tA73
  rw [ptsOf_append, show 8215 + (sA73).length = 8278 from by decide +kernel]
  exact (good73.of_sub subA73).append gtA74

def tA72 : List ℕ := sA72 ++ tA73

theorem gtA72 : GoodL (ptsOf fA 8151 tA72) := by
  unfold tA72
  rw [ptsOf_append, show 8151 + (sA72).length = 8215 from by decide +kernel]
  exact (good72.of_sub subA72).append gtA73

def tA71 : List ℕ := sA71 ++ tA72

theorem gtA71 : GoodL (ptsOf fA 8086 tA71) := by
  unfold tA71
  rw [ptsOf_append, show 8086 + (sA71).length = 8151 from by decide +kernel]
  exact (good71.of_sub subA71).append gtA72

def tA70 : List ℕ := sA70 ++ tA71

theorem gtA70 : GoodL (ptsOf fA 8021 tA70) := by
  unfold tA70
  rw [ptsOf_append, show 8021 + (sA70).length = 8086 from by decide +kernel]
  exact (good70.of_sub subA70).append gtA71

def tA69 : List ℕ := sA69 ++ tA70

theorem gtA69 : GoodL (ptsOf fA 7956 tA69) := by
  unfold tA69
  rw [ptsOf_append, show 7956 + (sA69).length = 8021 from by decide +kernel]
  exact (good69.of_sub subA69).append gtA70

def tA68 : List ℕ := sA68 ++ tA69

theorem gtA68 : GoodL (ptsOf fA 7890 tA68) := by
  unfold tA68
  rw [ptsOf_append, show 7890 + (sA68).length = 7956 from by decide +kernel]
  exact (good68.of_sub subA68).append gtA69

def tA67 : List ℕ := sA67 ++ tA68

theorem gtA67 : GoodL (ptsOf fA 7823 tA67) := by
  unfold tA67
  rw [ptsOf_append, show 7823 + (sA67).length = 7890 from by decide +kernel]
  exact (good67.of_sub subA67).append gtA68

def tA66 : List ℕ := sA66 ++ tA67

theorem gtA66 : GoodL (ptsOf fA 7756 tA66) := by
  unfold tA66
  rw [ptsOf_append, show 7756 + (sA66).length = 7823 from by decide +kernel]
  exact (good66.of_sub subA66).append gtA67

def tA65 : List ℕ := sA65 ++ tA66

theorem gtA65 : GoodL (ptsOf fA 7689 tA65) := by
  unfold tA65
  rw [ptsOf_append, show 7689 + (sA65).length = 7756 from by decide +kernel]
  exact (good65.of_sub subA65).append gtA66

def tA64 : List ℕ := sA64 ++ tA65

theorem gtA64 : GoodL (ptsOf fA 7621 tA64) := by
  unfold tA64
  rw [ptsOf_append, show 7621 + (sA64).length = 7689 from by decide +kernel]
  exact (good64.of_sub subA64).append gtA65

def tA63 : List ℕ := sA63 ++ tA64

theorem gtA63 : GoodL (ptsOf fA 7552 tA63) := by
  unfold tA63
  rw [ptsOf_append, show 7552 + (sA63).length = 7621 from by decide +kernel]
  exact (good63.of_sub subA63).append gtA64

def tA62 : List ℕ := sA62 ++ tA63

theorem gtA62 : GoodL (ptsOf fA 7482 tA62) := by
  unfold tA62
  rw [ptsOf_append, show 7482 + (sA62).length = 7552 from by decide +kernel]
  exact (good62.of_sub subA62).append gtA63

def tA61 : List ℕ := sA61 ++ tA62

theorem gtA61 : GoodL (ptsOf fA 7412 tA61) := by
  unfold tA61
  rw [ptsOf_append, show 7412 + (sA61).length = 7482 from by decide +kernel]
  exact (good61.of_sub subA61).append gtA62

def tA60 : List ℕ := sA60 ++ tA61

theorem gtA60 : GoodL (ptsOf fA 7341 tA60) := by
  unfold tA60
  rw [ptsOf_append, show 7341 + (sA60).length = 7412 from by decide +kernel]
  exact (good60.of_sub subA60).append gtA61

def tA59 : List ℕ := sA59 ++ tA60

theorem gtA59 : GoodL (ptsOf fA 7270 tA59) := by
  unfold tA59
  rw [ptsOf_append, show 7270 + (sA59).length = 7341 from by decide +kernel]
  exact (good59.of_sub subA59).append gtA60

def tA58 : List ℕ := sA58 ++ tA59

theorem gtA58 : GoodL (ptsOf fA 7198 tA58) := by
  unfold tA58
  rw [ptsOf_append, show 7198 + (sA58).length = 7270 from by decide +kernel]
  exact (good58.of_sub subA58).append gtA59

def tA57 : List ℕ := sA57 ++ tA58

theorem gtA57 : GoodL (ptsOf fA 7125 tA57) := by
  unfold tA57
  rw [ptsOf_append, show 7125 + (sA57).length = 7198 from by decide +kernel]
  exact (good57.of_sub subA57).append gtA58

def tA56 : List ℕ := sA56 ++ tA57

theorem gtA56 : GoodL (ptsOf fA 7051 tA56) := by
  unfold tA56
  rw [ptsOf_append, show 7051 + (sA56).length = 7125 from by decide +kernel]
  exact (good56.of_sub subA56).append gtA57

def tA55 : List ℕ := sA55 ++ tA56

theorem gtA55 : GoodL (ptsOf fA 6977 tA55) := by
  unfold tA55
  rw [ptsOf_append, show 6977 + (sA55).length = 7051 from by decide +kernel]
  exact (good55.of_sub subA55).append gtA56

def tA54 : List ℕ := sA54 ++ tA55

theorem gtA54 : GoodL (ptsOf fA 6902 tA54) := by
  unfold tA54
  rw [ptsOf_append, show 6902 + (sA54).length = 6977 from by decide +kernel]
  exact (good54.of_sub subA54).append gtA55

def tA53 : List ℕ := sA53 ++ tA54

theorem gtA53 : GoodL (ptsOf fA 6826 tA53) := by
  unfold tA53
  rw [ptsOf_append, show 6826 + (sA53).length = 6902 from by decide +kernel]
  exact (good53.of_sub subA53).append gtA54

def tA52 : List ℕ := sA52 ++ tA53

theorem gtA52 : GoodL (ptsOf fA 6749 tA52) := by
  unfold tA52
  rw [ptsOf_append, show 6749 + (sA52).length = 6826 from by decide +kernel]
  exact (good52.of_sub subA52).append gtA53

def tA51 : List ℕ := sA51 ++ tA52

theorem gtA51 : GoodL (ptsOf fA 6671 tA51) := by
  unfold tA51
  rw [ptsOf_append, show 6671 + (sA51).length = 6749 from by decide +kernel]
  exact (good51.of_sub subA51).append gtA52

def tA50 : List ℕ := sA50 ++ tA51

theorem gtA50 : GoodL (ptsOf fA 6592 tA50) := by
  unfold tA50
  rw [ptsOf_append, show 6592 + (sA50).length = 6671 from by decide +kernel]
  exact (good50.of_sub subA50).append gtA51

def tA49 : List ℕ := sA49 ++ tA50

theorem gtA49 : GoodL (ptsOf fA 6512 tA49) := by
  unfold tA49
  rw [ptsOf_append, show 6512 + (sA49).length = 6592 from by decide +kernel]
  exact (good49.of_sub subA49).append gtA50

def tA48 : List ℕ := sA48 ++ tA49

theorem gtA48 : GoodL (ptsOf fA 6431 tA48) := by
  unfold tA48
  rw [ptsOf_append, show 6431 + (sA48).length = 6512 from by decide +kernel]
  exact (good48.of_sub subA48).append gtA49

def tA47 : List ℕ := sA47 ++ tA48

theorem gtA47 : GoodL (ptsOf fA 6349 tA47) := by
  unfold tA47
  rw [ptsOf_append, show 6349 + (sA47).length = 6431 from by decide +kernel]
  exact (good47.of_sub subA47).append gtA48

def tA46 : List ℕ := sA46 ++ tA47

theorem gtA46 : GoodL (ptsOf fA 6266 tA46) := by
  unfold tA46
  rw [ptsOf_append, show 6266 + (sA46).length = 6349 from by decide +kernel]
  exact (good46.of_sub subA46).append gtA47

def tA45 : List ℕ := sA45 ++ tA46

theorem gtA45 : GoodL (ptsOf fA 6182 tA45) := by
  unfold tA45
  rw [ptsOf_append, show 6182 + (sA45).length = 6266 from by decide +kernel]
  exact (good45.of_sub subA45).append gtA46

def tA44 : List ℕ := sA44 ++ tA45

theorem gtA44 : GoodL (ptsOf fA 6097 tA44) := by
  unfold tA44
  rw [ptsOf_append, show 6097 + (sA44).length = 6182 from by decide +kernel]
  exact (good44.of_sub subA44).append gtA45

def tA43 : List ℕ := sA43 ++ tA44

theorem gtA43 : GoodL (ptsOf fA 6011 tA43) := by
  unfold tA43
  rw [ptsOf_append, show 6011 + (sA43).length = 6097 from by decide +kernel]
  exact (good43.of_sub subA43).append gtA44

def tA42 : List ℕ := sA42 ++ tA43

theorem gtA42 : GoodL (ptsOf fA 5923 tA42) := by
  unfold tA42
  rw [ptsOf_append, show 5923 + (sA42).length = 6011 from by decide +kernel]
  exact (good42.of_sub subA42).append gtA43

def tA41 : List ℕ := sA41 ++ tA42

theorem gtA41 : GoodL (ptsOf fA 5834 tA41) := by
  unfold tA41
  rw [ptsOf_append, show 5834 + (sA41).length = 5923 from by decide +kernel]
  exact (good41.of_sub subA41).append gtA42

def tA40 : List ℕ := sA40 ++ tA41

theorem gtA40 : GoodL (ptsOf fA 5744 tA40) := by
  unfold tA40
  rw [ptsOf_append, show 5744 + (sA40).length = 5834 from by decide +kernel]
  exact (good40.of_sub subA40).append gtA41

def tA39 : List ℕ := sA39 ++ tA40

theorem gtA39 : GoodL (ptsOf fA 5652 tA39) := by
  unfold tA39
  rw [ptsOf_append, show 5652 + (sA39).length = 5744 from by decide +kernel]
  exact (good39.of_sub subA39).append gtA40

def tA38 : List ℕ := sA38 ++ tA39

theorem gtA38 : GoodL (ptsOf fA 5559 tA38) := by
  unfold tA38
  rw [ptsOf_append, show 5559 + (sA38).length = 5652 from by decide +kernel]
  exact (good38.of_sub subA38).append gtA39

def tA37 : List ℕ := sA37 ++ tA38

theorem gtA37 : GoodL (ptsOf fA 5464 tA37) := by
  unfold tA37
  rw [ptsOf_append, show 5464 + (sA37).length = 5559 from by decide +kernel]
  exact (good37.of_sub subA37).append gtA38

def tA36 : List ℕ := sA36 ++ tA37

theorem gtA36 : GoodL (ptsOf fA 5367 tA36) := by
  unfold tA36
  rw [ptsOf_append, show 5367 + (sA36).length = 5464 from by decide +kernel]
  exact (good36.of_sub subA36).append gtA37

def tA35 : List ℕ := sA35 ++ tA36

theorem gtA35 : GoodL (ptsOf fA 5269 tA35) := by
  unfold tA35
  rw [ptsOf_append, show 5269 + (sA35).length = 5367 from by decide +kernel]
  exact (good35.of_sub subA35).append gtA36

def tA34 : List ℕ := sA34 ++ tA35

theorem gtA34 : GoodL (ptsOf fA 5169 tA34) := by
  unfold tA34
  rw [ptsOf_append, show 5169 + (sA34).length = 5269 from by decide +kernel]
  exact (good34.of_sub subA34).append gtA35

def tA33 : List ℕ := sA33 ++ tA34

theorem gtA33 : GoodL (ptsOf fA 5067 tA33) := by
  unfold tA33
  rw [ptsOf_append, show 5067 + (sA33).length = 5169 from by decide +kernel]
  exact (good33.of_sub subA33).append gtA34

def tA32 : List ℕ := sA32 ++ tA33

theorem gtA32 : GoodL (ptsOf fA 4963 tA32) := by
  unfold tA32
  rw [ptsOf_append, show 4963 + (sA32).length = 5067 from by decide +kernel]
  exact (good32.of_sub subA32).append gtA33

def tA31 : List ℕ := sA31 ++ tA32

theorem gtA31 : GoodL (ptsOf fA 4857 tA31) := by
  unfold tA31
  rw [ptsOf_append, show 4857 + (sA31).length = 4963 from by decide +kernel]
  exact (good31.of_sub subA31).append gtA32

def tA30 : List ℕ := sA30 ++ tA31

theorem gtA30 : GoodL (ptsOf fA 4748 tA30) := by
  unfold tA30
  rw [ptsOf_append, show 4748 + (sA30).length = 4857 from by decide +kernel]
  exact (good30.of_sub subA30).append gtA31

def tA29 : List ℕ := sA29 ++ tA30

theorem gtA29 : GoodL (ptsOf fA 4636 tA29) := by
  unfold tA29
  rw [ptsOf_append, show 4636 + (sA29).length = 4748 from by decide +kernel]
  exact (good29.of_sub subA29).append gtA30

def tA28 : List ℕ := sA28 ++ tA29

theorem gtA28 : GoodL (ptsOf fA 4522 tA28) := by
  unfold tA28
  rw [ptsOf_append, show 4522 + (sA28).length = 4636 from by decide +kernel]
  exact (good28.of_sub subA28).append gtA29

def tA27 : List ℕ := sA27 ++ tA28

theorem gtA27 : GoodL (ptsOf fA 4405 tA27) := by
  unfold tA27
  rw [ptsOf_append, show 4405 + (sA27).length = 4522 from by decide +kernel]
  exact (good27.of_sub subA27).append gtA28

def tA26 : List ℕ := sA26 ++ tA27

theorem gtA26 : GoodL (ptsOf fA 4285 tA26) := by
  unfold tA26
  rw [ptsOf_append, show 4285 + (sA26).length = 4405 from by decide +kernel]
  exact (good26.of_sub subA26).append gtA27

def tA25 : List ℕ := sA25 ++ tA26

theorem gtA25 : GoodL (ptsOf fA 4160 tA25) := by
  unfold tA25
  rw [ptsOf_append, show 4160 + (sA25).length = 4285 from by decide +kernel]
  exact (good25.of_sub subA25).append gtA26

def tA24 : List ℕ := sA24 ++ tA25

theorem gtA24 : GoodL (ptsOf fA 4033 tA24) := by
  unfold tA24
  rw [ptsOf_append, show 4033 + (sA24).length = 4160 from by decide +kernel]
  exact (good24.of_sub subA24).append gtA25

def tA23 : List ℕ := sA23 ++ tA24

theorem gtA23 : GoodL (ptsOf fA 3901 tA23) := by
  unfold tA23
  rw [ptsOf_append, show 3901 + (sA23).length = 4033 from by decide +kernel]
  exact (good23.of_sub subA23).append gtA24

def tA22 : List ℕ := sA22 ++ tA23

theorem gtA22 : GoodL (ptsOf fA 3765 tA22) := by
  unfold tA22
  rw [ptsOf_append, show 3765 + (sA22).length = 3901 from by decide +kernel]
  exact (good22.of_sub subA22).append gtA23

def tA21 : List ℕ := sA21 ++ tA22

theorem gtA21 : GoodL (ptsOf fA 3624 tA21) := by
  unfold tA21
  rw [ptsOf_append, show 3624 + (sA21).length = 3765 from by decide +kernel]
  exact (good21.of_sub subA21).append gtA22

def tA20 : List ℕ := sA20 ++ tA21

theorem gtA20 : GoodL (ptsOf fA 3477 tA20) := by
  unfold tA20
  rw [ptsOf_append, show 3477 + (sA20).length = 3624 from by decide +kernel]
  exact (good20.of_sub subA20).append gtA21

def tA19 : List ℕ := sA19 ++ tA20

theorem gtA19 : GoodL (ptsOf fA 3323 tA19) := by
  unfold tA19
  rw [ptsOf_append, show 3323 + (sA19).length = 3477 from by decide +kernel]
  exact (good19.of_sub subA19).append gtA20

def tA18 : List ℕ := sA18 ++ tA19

theorem gtA18 : GoodL (ptsOf fA 3161 tA18) := by
  unfold tA18
  rw [ptsOf_append, show 3161 + (sA18).length = 3323 from by decide +kernel]
  exact (good18.of_sub subA18).append gtA19

def tA17 : List ℕ := sA17 ++ tA18

theorem gtA17 : GoodL (ptsOf fA 2991 tA17) := by
  unfold tA17
  rw [ptsOf_append, show 2991 + (sA17).length = 3161 from by decide +kernel]
  exact (good17.of_sub subA17).append gtA18

def tA16 : List ℕ := sA16 ++ tA17

theorem gtA16 : GoodL (ptsOf fA 2816 tA16) := by
  unfold tA16
  rw [ptsOf_append, show 2816 + (sA16).length = 2991 from by decide +kernel]
  exact (good16.of_sub subA16).append gtA17

def tA15 : List ℕ := sA15 ++ tA16

theorem gtA15 : GoodL (ptsOf fA 2640 tA15) := by
  unfold tA15
  rw [ptsOf_append, show 2640 + (sA15).length = 2816 from by decide +kernel]
  exact (good15.of_sub subA15).append gtA16

def tA14 : List ℕ := sA14 ++ tA15

theorem gtA14 : GoodL (ptsOf fA 2464 tA14) := by
  unfold tA14
  rw [ptsOf_append, show 2464 + (sA14).length = 2640 from by decide +kernel]
  exact (good14.of_sub subA14).append gtA15

def tA13 : List ℕ := sA13 ++ tA14

theorem gtA13 : GoodL (ptsOf fA 2288 tA13) := by
  unfold tA13
  rw [ptsOf_append, show 2288 + (sA13).length = 2464 from by decide +kernel]
  exact (good13.of_sub subA13).append gtA14

def tA12 : List ℕ := sA12 ++ tA13

theorem gtA12 : GoodL (ptsOf fA 2113 tA12) := by
  unfold tA12
  rw [ptsOf_append, show 2113 + (sA12).length = 2288 from by decide +kernel]
  exact (good12.of_sub subA12).append gtA13

def tA11 : List ℕ := sA11 ++ tA12

theorem gtA11 : GoodL (ptsOf fA 1937 tA11) := by
  unfold tA11
  rw [ptsOf_append, show 1937 + (sA11).length = 2113 from by decide +kernel]
  exact (good11.of_sub subA11).append gtA12

def tA10 : List ℕ := sA10 ++ tA11

theorem gtA10 : GoodL (ptsOf fA 1761 tA10) := by
  unfold tA10
  rw [ptsOf_append, show 1761 + (sA10).length = 1937 from by decide +kernel]
  exact (good10.of_sub subA10).append gtA11

def tA9 : List ℕ := sA9 ++ tA10

theorem gtA9 : GoodL (ptsOf fA 1585 tA9) := by
  unfold tA9
  rw [ptsOf_append, show 1585 + (sA9).length = 1761 from by decide +kernel]
  exact (good9.of_sub subA9).append gtA10

def tA8 : List ℕ := sA8 ++ tA9

theorem gtA8 : GoodL (ptsOf fA 1409 tA8) := by
  unfold tA8
  rw [ptsOf_append, show 1409 + (sA8).length = 1585 from by decide +kernel]
  exact (good8.of_sub subA8).append gtA9

def tA7 : List ℕ := sA7 ++ tA8

theorem gtA7 : GoodL (ptsOf fA 1233 tA7) := by
  unfold tA7
  rw [ptsOf_append, show 1233 + (sA7).length = 1409 from by decide +kernel]
  exact (good7.of_sub subA7).append gtA8

def tA6 : List ℕ := sA6 ++ tA7

theorem gtA6 : GoodL (ptsOf fA 1058 tA6) := by
  unfold tA6
  rw [ptsOf_append, show 1058 + (sA6).length = 1233 from by decide +kernel]
  exact (good6.of_sub subA6).append gtA7

def tA5 : List ℕ := sA5 ++ tA6

theorem gtA5 : GoodL (ptsOf fA 882 tA5) := by
  unfold tA5
  rw [ptsOf_append, show 882 + (sA5).length = 1058 from by decide +kernel]
  exact (good5.of_sub subA5).append gtA6

def tA4 : List ℕ := sA4 ++ tA5

theorem gtA4 : GoodL (ptsOf fA 706 tA4) := by
  unfold tA4
  rw [ptsOf_append, show 706 + (sA4).length = 882 from by decide +kernel]
  exact (good4.of_sub subA4).append gtA5

def tA3 : List ℕ := sA3 ++ tA4

theorem gtA3 : GoodL (ptsOf fA 530 tA3) := by
  unfold tA3
  rw [ptsOf_append, show 530 + (sA3).length = 706 from by decide +kernel]
  exact (good3.of_sub subA3).append gtA4

def tA2 : List ℕ := sA2 ++ tA3

theorem gtA2 : GoodL (ptsOf fA 355 tA2) := by
  unfold tA2
  rw [ptsOf_append, show 355 + (sA2).length = 530 from by decide +kernel]
  exact (good2.of_sub subA2).append gtA3

def tA1 : List ℕ := sA1 ++ tA2

theorem gtA1 : GoodL (ptsOf fA 178 tA1) := by
  unfold tA1
  rw [ptsOf_append, show 178 + (sA1).length = 355 from by decide +kernel]
  exact (good1.of_sub subA1).append gtA2

def tA0 : List ℕ := sA0 ++ tA1

theorem gtA0 : GoodL (ptsOf fA 0 tA0) := by
  unfold tA0
  rw [ptsOf_append, show 0 + (sA0).length = 178 from by decide +kernel]
  exact (good0.of_sub subA0).append gtA1

def tB274 : List ℕ := sB274

theorem gtB274 : GoodL (ptsOf fB 11780 tB274) := good274.of_sub subB274

def tB273 : List ℕ := sB273 ++ tB274

theorem gtB273 : GoodL (ptsOf fB 11758 tB273) := by
  unfold tB273
  rw [ptsOf_append, show 11758 + (sB273).length = 11780 from by decide +kernel]
  exact (good273.of_sub subB273).append gtB274

def tB272 : List ℕ := sB272 ++ tB273

theorem gtB272 : GoodL (ptsOf fB 11736 tB272) := by
  unfold tB272
  rw [ptsOf_append, show 11736 + (sB272).length = 11758 from by decide +kernel]
  exact (good272.of_sub subB272).append gtB273

def tB271 : List ℕ := sB271 ++ tB272

theorem gtB271 : GoodL (ptsOf fB 11713 tB271) := by
  unfold tB271
  rw [ptsOf_append, show 11713 + (sB271).length = 11736 from by decide +kernel]
  exact (good271.of_sub subB271).append gtB272

def tB270 : List ℕ := sB270 ++ tB271

theorem gtB270 : GoodL (ptsOf fB 11691 tB270) := by
  unfold tB270
  rw [ptsOf_append, show 11691 + (sB270).length = 11713 from by decide +kernel]
  exact (good270.of_sub subB270).append gtB271

def tB269 : List ℕ := sB269 ++ tB270

theorem gtB269 : GoodL (ptsOf fB 11669 tB269) := by
  unfold tB269
  rw [ptsOf_append, show 11669 + (sB269).length = 11691 from by decide +kernel]
  exact (good269.of_sub subB269).append gtB270

def tB268 : List ℕ := sB268 ++ tB269

theorem gtB268 : GoodL (ptsOf fB 11646 tB268) := by
  unfold tB268
  rw [ptsOf_append, show 11646 + (sB268).length = 11669 from by decide +kernel]
  exact (good268.of_sub subB268).append gtB269

def tB267 : List ℕ := sB267 ++ tB268

theorem gtB267 : GoodL (ptsOf fB 11624 tB267) := by
  unfold tB267
  rw [ptsOf_append, show 11624 + (sB267).length = 11646 from by decide +kernel]
  exact (good267.of_sub subB267).append gtB268

def tB266 : List ℕ := sB266 ++ tB267

theorem gtB266 : GoodL (ptsOf fB 11602 tB266) := by
  unfold tB266
  rw [ptsOf_append, show 11602 + (sB266).length = 11624 from by decide +kernel]
  exact (good266.of_sub subB266).append gtB267

def tB265 : List ℕ := sB265 ++ tB266

theorem gtB265 : GoodL (ptsOf fB 11579 tB265) := by
  unfold tB265
  rw [ptsOf_append, show 11579 + (sB265).length = 11602 from by decide +kernel]
  exact (good265.of_sub subB265).append gtB266

def tB264 : List ℕ := sB264 ++ tB265

theorem gtB264 : GoodL (ptsOf fB 11556 tB264) := by
  unfold tB264
  rw [ptsOf_append, show 11556 + (sB264).length = 11579 from by decide +kernel]
  exact (good264.of_sub subB264).append gtB265

def tB263 : List ℕ := sB263 ++ tB264

theorem gtB263 : GoodL (ptsOf fB 11534 tB263) := by
  unfold tB263
  rw [ptsOf_append, show 11534 + (sB263).length = 11556 from by decide +kernel]
  exact (good263.of_sub subB263).append gtB264

def tB262 : List ℕ := sB262 ++ tB263

theorem gtB262 : GoodL (ptsOf fB 11511 tB262) := by
  unfold tB262
  rw [ptsOf_append, show 11511 + (sB262).length = 11534 from by decide +kernel]
  exact (good262.of_sub subB262).append gtB263

def tB261 : List ℕ := sB261 ++ tB262

theorem gtB261 : GoodL (ptsOf fB 11488 tB261) := by
  unfold tB261
  rw [ptsOf_append, show 11488 + (sB261).length = 11511 from by decide +kernel]
  exact (good261.of_sub subB261).append gtB262

def tB260 : List ℕ := sB260 ++ tB261

theorem gtB260 : GoodL (ptsOf fB 11466 tB260) := by
  unfold tB260
  rw [ptsOf_append, show 11466 + (sB260).length = 11488 from by decide +kernel]
  exact (good260.of_sub subB260).append gtB261

def tB259 : List ℕ := sB259 ++ tB260

theorem gtB259 : GoodL (ptsOf fB 11443 tB259) := by
  unfold tB259
  rw [ptsOf_append, show 11443 + (sB259).length = 11466 from by decide +kernel]
  exact (good259.of_sub subB259).append gtB260

def tB258 : List ℕ := sB258 ++ tB259

theorem gtB258 : GoodL (ptsOf fB 11420 tB258) := by
  unfold tB258
  rw [ptsOf_append, show 11420 + (sB258).length = 11443 from by decide +kernel]
  exact (good258.of_sub subB258).append gtB259

def tB257 : List ℕ := sB257 ++ tB258

theorem gtB257 : GoodL (ptsOf fB 11397 tB257) := by
  unfold tB257
  rw [ptsOf_append, show 11397 + (sB257).length = 11420 from by decide +kernel]
  exact (good257.of_sub subB257).append gtB258

def tB256 : List ℕ := sB256 ++ tB257

theorem gtB256 : GoodL (ptsOf fB 11374 tB256) := by
  unfold tB256
  rw [ptsOf_append, show 11374 + (sB256).length = 11397 from by decide +kernel]
  exact (good256.of_sub subB256).append gtB257

def tB255 : List ℕ := sB255 ++ tB256

theorem gtB255 : GoodL (ptsOf fB 11351 tB255) := by
  unfold tB255
  rw [ptsOf_append, show 11351 + (sB255).length = 11374 from by decide +kernel]
  exact (good255.of_sub subB255).append gtB256

def tB254 : List ℕ := sB254 ++ tB255

theorem gtB254 : GoodL (ptsOf fB 11328 tB254) := by
  unfold tB254
  rw [ptsOf_append, show 11328 + (sB254).length = 11351 from by decide +kernel]
  exact (good254.of_sub subB254).append gtB255

def tB253 : List ℕ := sB253 ++ tB254

theorem gtB253 : GoodL (ptsOf fB 11305 tB253) := by
  unfold tB253
  rw [ptsOf_append, show 11305 + (sB253).length = 11328 from by decide +kernel]
  exact (good253.of_sub subB253).append gtB254

def tB252 : List ℕ := sB252 ++ tB253

theorem gtB252 : GoodL (ptsOf fB 11282 tB252) := by
  unfold tB252
  rw [ptsOf_append, show 11282 + (sB252).length = 11305 from by decide +kernel]
  exact (good252.of_sub subB252).append gtB253

def tB251 : List ℕ := sB251 ++ tB252

theorem gtB251 : GoodL (ptsOf fB 11259 tB251) := by
  unfold tB251
  rw [ptsOf_append, show 11259 + (sB251).length = 11282 from by decide +kernel]
  exact (good251.of_sub subB251).append gtB252

def tB250 : List ℕ := sB250 ++ tB251

theorem gtB250 : GoodL (ptsOf fB 11235 tB250) := by
  unfold tB250
  rw [ptsOf_append, show 11235 + (sB250).length = 11259 from by decide +kernel]
  exact (good250.of_sub subB250).append gtB251

def tB249 : List ℕ := sB249 ++ tB250

theorem gtB249 : GoodL (ptsOf fB 11212 tB249) := by
  unfold tB249
  rw [ptsOf_append, show 11212 + (sB249).length = 11235 from by decide +kernel]
  exact (good249.of_sub subB249).append gtB250

def tB248 : List ℕ := sB248 ++ tB249

theorem gtB248 : GoodL (ptsOf fB 11189 tB248) := by
  unfold tB248
  rw [ptsOf_append, show 11189 + (sB248).length = 11212 from by decide +kernel]
  exact (good248.of_sub subB248).append gtB249

def tB247 : List ℕ := sB247 ++ tB248

theorem gtB247 : GoodL (ptsOf fB 11165 tB247) := by
  unfold tB247
  rw [ptsOf_append, show 11165 + (sB247).length = 11189 from by decide +kernel]
  exact (good247.of_sub subB247).append gtB248

def tB246 : List ℕ := sB246 ++ tB247

theorem gtB246 : GoodL (ptsOf fB 11142 tB246) := by
  unfold tB246
  rw [ptsOf_append, show 11142 + (sB246).length = 11165 from by decide +kernel]
  exact (good246.of_sub subB246).append gtB247

def tB245 : List ℕ := sB245 ++ tB246

theorem gtB245 : GoodL (ptsOf fB 11118 tB245) := by
  unfold tB245
  rw [ptsOf_append, show 11118 + (sB245).length = 11142 from by decide +kernel]
  exact (good245.of_sub subB245).append gtB246

def tB244 : List ℕ := sB244 ++ tB245

theorem gtB244 : GoodL (ptsOf fB 11095 tB244) := by
  unfold tB244
  rw [ptsOf_append, show 11095 + (sB244).length = 11118 from by decide +kernel]
  exact (good244.of_sub subB244).append gtB245

def tB243 : List ℕ := sB243 ++ tB244

theorem gtB243 : GoodL (ptsOf fB 11071 tB243) := by
  unfold tB243
  rw [ptsOf_append, show 11071 + (sB243).length = 11095 from by decide +kernel]
  exact (good243.of_sub subB243).append gtB244

def tB242 : List ℕ := sB242 ++ tB243

theorem gtB242 : GoodL (ptsOf fB 11048 tB242) := by
  unfold tB242
  rw [ptsOf_append, show 11048 + (sB242).length = 11071 from by decide +kernel]
  exact (good242.of_sub subB242).append gtB243

def tB241 : List ℕ := sB241 ++ tB242

theorem gtB241 : GoodL (ptsOf fB 11024 tB241) := by
  unfold tB241
  rw [ptsOf_append, show 11024 + (sB241).length = 11048 from by decide +kernel]
  exact (good241.of_sub subB241).append gtB242

def tB240 : List ℕ := sB240 ++ tB241

theorem gtB240 : GoodL (ptsOf fB 11000 tB240) := by
  unfold tB240
  rw [ptsOf_append, show 11000 + (sB240).length = 11024 from by decide +kernel]
  exact (good240.of_sub subB240).append gtB241

def tB239 : List ℕ := sB239 ++ tB240

theorem gtB239 : GoodL (ptsOf fB 10976 tB239) := by
  unfold tB239
  rw [ptsOf_append, show 10976 + (sB239).length = 11000 from by decide +kernel]
  exact (good239.of_sub subB239).append gtB240

def tB238 : List ℕ := sB238 ++ tB239

theorem gtB238 : GoodL (ptsOf fB 10953 tB238) := by
  unfold tB238
  rw [ptsOf_append, show 10953 + (sB238).length = 10976 from by decide +kernel]
  exact (good238.of_sub subB238).append gtB239

def tB237 : List ℕ := sB237 ++ tB238

theorem gtB237 : GoodL (ptsOf fB 10929 tB237) := by
  unfold tB237
  rw [ptsOf_append, show 10929 + (sB237).length = 10953 from by decide +kernel]
  exact (good237.of_sub subB237).append gtB238

def tB236 : List ℕ := sB236 ++ tB237

theorem gtB236 : GoodL (ptsOf fB 10905 tB236) := by
  unfold tB236
  rw [ptsOf_append, show 10905 + (sB236).length = 10929 from by decide +kernel]
  exact (good236.of_sub subB236).append gtB237

def tB235 : List ℕ := sB235 ++ tB236

theorem gtB235 : GoodL (ptsOf fB 10881 tB235) := by
  unfold tB235
  rw [ptsOf_append, show 10881 + (sB235).length = 10905 from by decide +kernel]
  exact (good235.of_sub subB235).append gtB236

def tB234 : List ℕ := sB234 ++ tB235

theorem gtB234 : GoodL (ptsOf fB 10857 tB234) := by
  unfold tB234
  rw [ptsOf_append, show 10857 + (sB234).length = 10881 from by decide +kernel]
  exact (good234.of_sub subB234).append gtB235

def tB233 : List ℕ := sB233 ++ tB234

theorem gtB233 : GoodL (ptsOf fB 10833 tB233) := by
  unfold tB233
  rw [ptsOf_append, show 10833 + (sB233).length = 10857 from by decide +kernel]
  exact (good233.of_sub subB233).append gtB234

def tB232 : List ℕ := sB232 ++ tB233

theorem gtB232 : GoodL (ptsOf fB 10809 tB232) := by
  unfold tB232
  rw [ptsOf_append, show 10809 + (sB232).length = 10833 from by decide +kernel]
  exact (good232.of_sub subB232).append gtB233

def tB231 : List ℕ := sB231 ++ tB232

theorem gtB231 : GoodL (ptsOf fB 10784 tB231) := by
  unfold tB231
  rw [ptsOf_append, show 10784 + (sB231).length = 10809 from by decide +kernel]
  exact (good231.of_sub subB231).append gtB232

def tB230 : List ℕ := sB230 ++ tB231

theorem gtB230 : GoodL (ptsOf fB 10760 tB230) := by
  unfold tB230
  rw [ptsOf_append, show 10760 + (sB230).length = 10784 from by decide +kernel]
  exact (good230.of_sub subB230).append gtB231

def tB229 : List ℕ := sB229 ++ tB230

theorem gtB229 : GoodL (ptsOf fB 10736 tB229) := by
  unfold tB229
  rw [ptsOf_append, show 10736 + (sB229).length = 10760 from by decide +kernel]
  exact (good229.of_sub subB229).append gtB230

def tB228 : List ℕ := sB228 ++ tB229

theorem gtB228 : GoodL (ptsOf fB 10711 tB228) := by
  unfold tB228
  rw [ptsOf_append, show 10711 + (sB228).length = 10736 from by decide +kernel]
  exact (good228.of_sub subB228).append gtB229

def tB227 : List ℕ := sB227 ++ tB228

theorem gtB227 : GoodL (ptsOf fB 10687 tB227) := by
  unfold tB227
  rw [ptsOf_append, show 10687 + (sB227).length = 10711 from by decide +kernel]
  exact (good227.of_sub subB227).append gtB228

def tB226 : List ℕ := sB226 ++ tB227

theorem gtB226 : GoodL (ptsOf fB 10662 tB226) := by
  unfold tB226
  rw [ptsOf_append, show 10662 + (sB226).length = 10687 from by decide +kernel]
  exact (good226.of_sub subB226).append gtB227

def tB225 : List ℕ := sB225 ++ tB226

theorem gtB225 : GoodL (ptsOf fB 10638 tB225) := by
  unfold tB225
  rw [ptsOf_append, show 10638 + (sB225).length = 10662 from by decide +kernel]
  exact (good225.of_sub subB225).append gtB226

def tB224 : List ℕ := sB224 ++ tB225

theorem gtB224 : GoodL (ptsOf fB 10613 tB224) := by
  unfold tB224
  rw [ptsOf_append, show 10613 + (sB224).length = 10638 from by decide +kernel]
  exact (good224.of_sub subB224).append gtB225

def tB223 : List ℕ := sB223 ++ tB224

theorem gtB223 : GoodL (ptsOf fB 10588 tB223) := by
  unfold tB223
  rw [ptsOf_append, show 10588 + (sB223).length = 10613 from by decide +kernel]
  exact (good223.of_sub subB223).append gtB224

def tB222 : List ℕ := sB222 ++ tB223

theorem gtB222 : GoodL (ptsOf fB 10564 tB222) := by
  unfold tB222
  rw [ptsOf_append, show 10564 + (sB222).length = 10588 from by decide +kernel]
  exact (good222.of_sub subB222).append gtB223

def tB221 : List ℕ := sB221 ++ tB222

theorem gtB221 : GoodL (ptsOf fB 10539 tB221) := by
  unfold tB221
  rw [ptsOf_append, show 10539 + (sB221).length = 10564 from by decide +kernel]
  exact (good221.of_sub subB221).append gtB222

def tB220 : List ℕ := sB220 ++ tB221

theorem gtB220 : GoodL (ptsOf fB 10514 tB220) := by
  unfold tB220
  rw [ptsOf_append, show 10514 + (sB220).length = 10539 from by decide +kernel]
  exact (good220.of_sub subB220).append gtB221

def tB219 : List ℕ := sB219 ++ tB220

theorem gtB219 : GoodL (ptsOf fB 10489 tB219) := by
  unfold tB219
  rw [ptsOf_append, show 10489 + (sB219).length = 10514 from by decide +kernel]
  exact (good219.of_sub subB219).append gtB220

def tB218 : List ℕ := sB218 ++ tB219

theorem gtB218 : GoodL (ptsOf fB 10464 tB218) := by
  unfold tB218
  rw [ptsOf_append, show 10464 + (sB218).length = 10489 from by decide +kernel]
  exact (good218.of_sub subB218).append gtB219

def tB217 : List ℕ := sB217 ++ tB218

theorem gtB217 : GoodL (ptsOf fB 10439 tB217) := by
  unfold tB217
  rw [ptsOf_append, show 10439 + (sB217).length = 10464 from by decide +kernel]
  exact (good217.of_sub subB217).append gtB218

def tB216 : List ℕ := sB216 ++ tB217

theorem gtB216 : GoodL (ptsOf fB 10414 tB216) := by
  unfold tB216
  rw [ptsOf_append, show 10414 + (sB216).length = 10439 from by decide +kernel]
  exact (good216.of_sub subB216).append gtB217

def tB215 : List ℕ := sB215 ++ tB216

theorem gtB215 : GoodL (ptsOf fB 10389 tB215) := by
  unfold tB215
  rw [ptsOf_append, show 10389 + (sB215).length = 10414 from by decide +kernel]
  exact (good215.of_sub subB215).append gtB216

def tB214 : List ℕ := sB214 ++ tB215

theorem gtB214 : GoodL (ptsOf fB 10364 tB214) := by
  unfold tB214
  rw [ptsOf_append, show 10364 + (sB214).length = 10389 from by decide +kernel]
  exact (good214.of_sub subB214).append gtB215

def tB213 : List ℕ := sB213 ++ tB214

theorem gtB213 : GoodL (ptsOf fB 10339 tB213) := by
  unfold tB213
  rw [ptsOf_append, show 10339 + (sB213).length = 10364 from by decide +kernel]
  exact (good213.of_sub subB213).append gtB214

def tB212 : List ℕ := sB212 ++ tB213

theorem gtB212 : GoodL (ptsOf fB 10314 tB212) := by
  unfold tB212
  rw [ptsOf_append, show 10314 + (sB212).length = 10339 from by decide +kernel]
  exact (good212.of_sub subB212).append gtB213

def tB211 : List ℕ := sB211 ++ tB212

theorem gtB211 : GoodL (ptsOf fB 10288 tB211) := by
  unfold tB211
  rw [ptsOf_append, show 10288 + (sB211).length = 10314 from by decide +kernel]
  exact (good211.of_sub subB211).append gtB212

def tB210 : List ℕ := sB210 ++ tB211

theorem gtB210 : GoodL (ptsOf fB 10263 tB210) := by
  unfold tB210
  rw [ptsOf_append, show 10263 + (sB210).length = 10288 from by decide +kernel]
  exact (good210.of_sub subB210).append gtB211

def tB209 : List ℕ := sB209 ++ tB210

theorem gtB209 : GoodL (ptsOf fB 10237 tB209) := by
  unfold tB209
  rw [ptsOf_append, show 10237 + (sB209).length = 10263 from by decide +kernel]
  exact (good209.of_sub subB209).append gtB210

def tB208 : List ℕ := sB208 ++ tB209

theorem gtB208 : GoodL (ptsOf fB 10212 tB208) := by
  unfold tB208
  rw [ptsOf_append, show 10212 + (sB208).length = 10237 from by decide +kernel]
  exact (good208.of_sub subB208).append gtB209

def tB207 : List ℕ := sB207 ++ tB208

theorem gtB207 : GoodL (ptsOf fB 10186 tB207) := by
  unfold tB207
  rw [ptsOf_append, show 10186 + (sB207).length = 10212 from by decide +kernel]
  exact (good207.of_sub subB207).append gtB208

def tB206 : List ℕ := sB206 ++ tB207

theorem gtB206 : GoodL (ptsOf fB 10160 tB206) := by
  unfold tB206
  rw [ptsOf_append, show 10160 + (sB206).length = 10186 from by decide +kernel]
  exact (good206.of_sub subB206).append gtB207

def tB205 : List ℕ := sB205 ++ tB206

theorem gtB205 : GoodL (ptsOf fB 10135 tB205) := by
  unfold tB205
  rw [ptsOf_append, show 10135 + (sB205).length = 10160 from by decide +kernel]
  exact (good205.of_sub subB205).append gtB206

def tB204 : List ℕ := sB204 ++ tB205

theorem gtB204 : GoodL (ptsOf fB 10109 tB204) := by
  unfold tB204
  rw [ptsOf_append, show 10109 + (sB204).length = 10135 from by decide +kernel]
  exact (good204.of_sub subB204).append gtB205

def tB203 : List ℕ := sB203 ++ tB204

theorem gtB203 : GoodL (ptsOf fB 10083 tB203) := by
  unfold tB203
  rw [ptsOf_append, show 10083 + (sB203).length = 10109 from by decide +kernel]
  exact (good203.of_sub subB203).append gtB204

def tB202 : List ℕ := sB202 ++ tB203

theorem gtB202 : GoodL (ptsOf fB 10057 tB202) := by
  unfold tB202
  rw [ptsOf_append, show 10057 + (sB202).length = 10083 from by decide +kernel]
  exact (good202.of_sub subB202).append gtB203

def tB201 : List ℕ := sB201 ++ tB202

theorem gtB201 : GoodL (ptsOf fB 10031 tB201) := by
  unfold tB201
  rw [ptsOf_append, show 10031 + (sB201).length = 10057 from by decide +kernel]
  exact (good201.of_sub subB201).append gtB202

def tB200 : List ℕ := sB200 ++ tB201

theorem gtB200 : GoodL (ptsOf fB 10005 tB200) := by
  unfold tB200
  rw [ptsOf_append, show 10005 + (sB200).length = 10031 from by decide +kernel]
  exact (good200.of_sub subB200).append gtB201

def tB199 : List ℕ := sB199 ++ tB200

theorem gtB199 : GoodL (ptsOf fB 9979 tB199) := by
  unfold tB199
  rw [ptsOf_append, show 9979 + (sB199).length = 10005 from by decide +kernel]
  exact (good199.of_sub subB199).append gtB200

def tB198 : List ℕ := sB198 ++ tB199

theorem gtB198 : GoodL (ptsOf fB 9953 tB198) := by
  unfold tB198
  rw [ptsOf_append, show 9953 + (sB198).length = 9979 from by decide +kernel]
  exact (good198.of_sub subB198).append gtB199

def tB197 : List ℕ := sB197 ++ tB198

theorem gtB197 : GoodL (ptsOf fB 9926 tB197) := by
  unfold tB197
  rw [ptsOf_append, show 9926 + (sB197).length = 9953 from by decide +kernel]
  exact (good197.of_sub subB197).append gtB198

def tB196 : List ℕ := sB196 ++ tB197

theorem gtB196 : GoodL (ptsOf fB 9900 tB196) := by
  unfold tB196
  rw [ptsOf_append, show 9900 + (sB196).length = 9926 from by decide +kernel]
  exact (good196.of_sub subB196).append gtB197

def tB195 : List ℕ := sB195 ++ tB196

theorem gtB195 : GoodL (ptsOf fB 9874 tB195) := by
  unfold tB195
  rw [ptsOf_append, show 9874 + (sB195).length = 9900 from by decide +kernel]
  exact (good195.of_sub subB195).append gtB196

def tB194 : List ℕ := sB194 ++ tB195

theorem gtB194 : GoodL (ptsOf fB 9847 tB194) := by
  unfold tB194
  rw [ptsOf_append, show 9847 + (sB194).length = 9874 from by decide +kernel]
  exact (good194.of_sub subB194).append gtB195

def tB193 : List ℕ := sB193 ++ tB194

theorem gtB193 : GoodL (ptsOf fB 9821 tB193) := by
  unfold tB193
  rw [ptsOf_append, show 9821 + (sB193).length = 9847 from by decide +kernel]
  exact (good193.of_sub subB193).append gtB194

def tB192 : List ℕ := sB192 ++ tB193

theorem gtB192 : GoodL (ptsOf fB 9794 tB192) := by
  unfold tB192
  rw [ptsOf_append, show 9794 + (sB192).length = 9821 from by decide +kernel]
  exact (good192.of_sub subB192).append gtB193

def tB191 : List ℕ := sB191 ++ tB192

theorem gtB191 : GoodL (ptsOf fB 9767 tB191) := by
  unfold tB191
  rw [ptsOf_append, show 9767 + (sB191).length = 9794 from by decide +kernel]
  exact (good191.of_sub subB191).append gtB192

def tB190 : List ℕ := sB190 ++ tB191

theorem gtB190 : GoodL (ptsOf fB 9740 tB190) := by
  unfold tB190
  rw [ptsOf_append, show 9740 + (sB190).length = 9767 from by decide +kernel]
  exact (good190.of_sub subB190).append gtB191

def tB189 : List ℕ := sB189 ++ tB190

theorem gtB189 : GoodL (ptsOf fB 9714 tB189) := by
  unfold tB189
  rw [ptsOf_append, show 9714 + (sB189).length = 9740 from by decide +kernel]
  exact (good189.of_sub subB189).append gtB190

def tB188 : List ℕ := sB188 ++ tB189

theorem gtB188 : GoodL (ptsOf fB 9687 tB188) := by
  unfold tB188
  rw [ptsOf_append, show 9687 + (sB188).length = 9714 from by decide +kernel]
  exact (good188.of_sub subB188).append gtB189

def tB187 : List ℕ := sB187 ++ tB188

theorem gtB187 : GoodL (ptsOf fB 9660 tB187) := by
  unfold tB187
  rw [ptsOf_append, show 9660 + (sB187).length = 9687 from by decide +kernel]
  exact (good187.of_sub subB187).append gtB188

def tB186 : List ℕ := sB186 ++ tB187

theorem gtB186 : GoodL (ptsOf fB 9633 tB186) := by
  unfold tB186
  rw [ptsOf_append, show 9633 + (sB186).length = 9660 from by decide +kernel]
  exact (good186.of_sub subB186).append gtB187

def tB185 : List ℕ := sB185 ++ tB186

theorem gtB185 : GoodL (ptsOf fB 9605 tB185) := by
  unfold tB185
  rw [ptsOf_append, show 9605 + (sB185).length = 9633 from by decide +kernel]
  exact (good185.of_sub subB185).append gtB186

def tB184 : List ℕ := sB184 ++ tB185

theorem gtB184 : GoodL (ptsOf fB 9578 tB184) := by
  unfold tB184
  rw [ptsOf_append, show 9578 + (sB184).length = 9605 from by decide +kernel]
  exact (good184.of_sub subB184).append gtB185

def tB183 : List ℕ := sB183 ++ tB184

theorem gtB183 : GoodL (ptsOf fB 9551 tB183) := by
  unfold tB183
  rw [ptsOf_append, show 9551 + (sB183).length = 9578 from by decide +kernel]
  exact (good183.of_sub subB183).append gtB184

def tB182 : List ℕ := sB182 ++ tB183

theorem gtB182 : GoodL (ptsOf fB 9523 tB182) := by
  unfold tB182
  rw [ptsOf_append, show 9523 + (sB182).length = 9551 from by decide +kernel]
  exact (good182.of_sub subB182).append gtB183

def tB181 : List ℕ := sB181 ++ tB182

theorem gtB181 : GoodL (ptsOf fB 9496 tB181) := by
  unfold tB181
  rw [ptsOf_append, show 9496 + (sB181).length = 9523 from by decide +kernel]
  exact (good181.of_sub subB181).append gtB182

def tB180 : List ℕ := sB180 ++ tB181

theorem gtB180 : GoodL (ptsOf fB 9468 tB180) := by
  unfold tB180
  rw [ptsOf_append, show 9468 + (sB180).length = 9496 from by decide +kernel]
  exact (good180.of_sub subB180).append gtB181

def tB179 : List ℕ := sB179 ++ tB180

theorem gtB179 : GoodL (ptsOf fB 9441 tB179) := by
  unfold tB179
  rw [ptsOf_append, show 9441 + (sB179).length = 9468 from by decide +kernel]
  exact (good179.of_sub subB179).append gtB180

def tB178 : List ℕ := sB178 ++ tB179

theorem gtB178 : GoodL (ptsOf fB 9413 tB178) := by
  unfold tB178
  rw [ptsOf_append, show 9413 + (sB178).length = 9441 from by decide +kernel]
  exact (good178.of_sub subB178).append gtB179

def tB177 : List ℕ := sB177 ++ tB178

theorem gtB177 : GoodL (ptsOf fB 9385 tB177) := by
  unfold tB177
  rw [ptsOf_append, show 9385 + (sB177).length = 9413 from by decide +kernel]
  exact (good177.of_sub subB177).append gtB178

def tB176 : List ℕ := sB176 ++ tB177

theorem gtB176 : GoodL (ptsOf fB 9357 tB176) := by
  unfold tB176
  rw [ptsOf_append, show 9357 + (sB176).length = 9385 from by decide +kernel]
  exact (good176.of_sub subB176).append gtB177

def tB175 : List ℕ := sB175 ++ tB176

theorem gtB175 : GoodL (ptsOf fB 9329 tB175) := by
  unfold tB175
  rw [ptsOf_append, show 9329 + (sB175).length = 9357 from by decide +kernel]
  exact (good175.of_sub subB175).append gtB176

def tB174 : List ℕ := sB174 ++ tB175

theorem gtB174 : GoodL (ptsOf fB 9301 tB174) := by
  unfold tB174
  rw [ptsOf_append, show 9301 + (sB174).length = 9329 from by decide +kernel]
  exact (good174.of_sub subB174).append gtB175

def tB173 : List ℕ := sB173 ++ tB174

theorem gtB173 : GoodL (ptsOf fB 9273 tB173) := by
  unfold tB173
  rw [ptsOf_append, show 9273 + (sB173).length = 9301 from by decide +kernel]
  exact (good173.of_sub subB173).append gtB174

def tB172 : List ℕ := sB172 ++ tB173

theorem gtB172 : GoodL (ptsOf fB 9245 tB172) := by
  unfold tB172
  rw [ptsOf_append, show 9245 + (sB172).length = 9273 from by decide +kernel]
  exact (good172.of_sub subB172).append gtB173

def tB171 : List ℕ := sB171 ++ tB172

theorem gtB171 : GoodL (ptsOf fB 9217 tB171) := by
  unfold tB171
  rw [ptsOf_append, show 9217 + (sB171).length = 9245 from by decide +kernel]
  exact (good171.of_sub subB171).append gtB172

def tB170 : List ℕ := sB170 ++ tB171

theorem gtB170 : GoodL (ptsOf fB 9188 tB170) := by
  unfold tB170
  rw [ptsOf_append, show 9188 + (sB170).length = 9217 from by decide +kernel]
  exact (good170.of_sub subB170).append gtB171

def tB169 : List ℕ := sB169 ++ tB170

theorem gtB169 : GoodL (ptsOf fB 9160 tB169) := by
  unfold tB169
  rw [ptsOf_append, show 9160 + (sB169).length = 9188 from by decide +kernel]
  exact (good169.of_sub subB169).append gtB170

def tB168 : List ℕ := sB168 ++ tB169

theorem gtB168 : GoodL (ptsOf fB 9131 tB168) := by
  unfold tB168
  rw [ptsOf_append, show 9131 + (sB168).length = 9160 from by decide +kernel]
  exact (good168.of_sub subB168).append gtB169

def tB167 : List ℕ := sB167 ++ tB168

theorem gtB167 : GoodL (ptsOf fB 9103 tB167) := by
  unfold tB167
  rw [ptsOf_append, show 9103 + (sB167).length = 9131 from by decide +kernel]
  exact (good167.of_sub subB167).append gtB168

def tB166 : List ℕ := sB166 ++ tB167

theorem gtB166 : GoodL (ptsOf fB 9074 tB166) := by
  unfold tB166
  rw [ptsOf_append, show 9074 + (sB166).length = 9103 from by decide +kernel]
  exact (good166.of_sub subB166).append gtB167

def tB165 : List ℕ := sB165 ++ tB166

theorem gtB165 : GoodL (ptsOf fB 9045 tB165) := by
  unfold tB165
  rw [ptsOf_append, show 9045 + (sB165).length = 9074 from by decide +kernel]
  exact (good165.of_sub subB165).append gtB166

def tB164 : List ℕ := sB164 ++ tB165

theorem gtB164 : GoodL (ptsOf fB 9016 tB164) := by
  unfold tB164
  rw [ptsOf_append, show 9016 + (sB164).length = 9045 from by decide +kernel]
  exact (good164.of_sub subB164).append gtB165

def tB163 : List ℕ := sB163 ++ tB164

theorem gtB163 : GoodL (ptsOf fB 8987 tB163) := by
  unfold tB163
  rw [ptsOf_append, show 8987 + (sB163).length = 9016 from by decide +kernel]
  exact (good163.of_sub subB163).append gtB164

def tB162 : List ℕ := sB162 ++ tB163

theorem gtB162 : GoodL (ptsOf fB 8958 tB162) := by
  unfold tB162
  rw [ptsOf_append, show 8958 + (sB162).length = 8987 from by decide +kernel]
  exact (good162.of_sub subB162).append gtB163

def tB161 : List ℕ := sB161 ++ tB162

theorem gtB161 : GoodL (ptsOf fB 8929 tB161) := by
  unfold tB161
  rw [ptsOf_append, show 8929 + (sB161).length = 8958 from by decide +kernel]
  exact (good161.of_sub subB161).append gtB162

def tB160 : List ℕ := sB160 ++ tB161

theorem gtB160 : GoodL (ptsOf fB 8900 tB160) := by
  unfold tB160
  rw [ptsOf_append, show 8900 + (sB160).length = 8929 from by decide +kernel]
  exact (good160.of_sub subB160).append gtB161

def tB159 : List ℕ := sB159 ++ tB160

theorem gtB159 : GoodL (ptsOf fB 8870 tB159) := by
  unfold tB159
  rw [ptsOf_append, show 8870 + (sB159).length = 8900 from by decide +kernel]
  exact (good159.of_sub subB159).append gtB160

def tB158 : List ℕ := sB158 ++ tB159

theorem gtB158 : GoodL (ptsOf fB 8841 tB158) := by
  unfold tB158
  rw [ptsOf_append, show 8841 + (sB158).length = 8870 from by decide +kernel]
  exact (good158.of_sub subB158).append gtB159

def tB157 : List ℕ := sB157 ++ tB158

theorem gtB157 : GoodL (ptsOf fB 8811 tB157) := by
  unfold tB157
  rw [ptsOf_append, show 8811 + (sB157).length = 8841 from by decide +kernel]
  exact (good157.of_sub subB157).append gtB158

def tB156 : List ℕ := sB156 ++ tB157

theorem gtB156 : GoodL (ptsOf fB 8781 tB156) := by
  unfold tB156
  rw [ptsOf_append, show 8781 + (sB156).length = 8811 from by decide +kernel]
  exact (good156.of_sub subB156).append gtB157

def tB155 : List ℕ := sB155 ++ tB156

theorem gtB155 : GoodL (ptsOf fB 8752 tB155) := by
  unfold tB155
  rw [ptsOf_append, show 8752 + (sB155).length = 8781 from by decide +kernel]
  exact (good155.of_sub subB155).append gtB156

def tB154 : List ℕ := sB154 ++ tB155

theorem gtB154 : GoodL (ptsOf fB 8722 tB154) := by
  unfold tB154
  rw [ptsOf_append, show 8722 + (sB154).length = 8752 from by decide +kernel]
  exact (good154.of_sub subB154).append gtB155

def tB153 : List ℕ := sB153 ++ tB154

theorem gtB153 : GoodL (ptsOf fB 8691 tB153) := by
  unfold tB153
  rw [ptsOf_append, show 8691 + (sB153).length = 8722 from by decide +kernel]
  exact (good153.of_sub subB153).append gtB154

def tB152 : List ℕ := sB152 ++ tB153

theorem gtB152 : GoodL (ptsOf fB 8661 tB152) := by
  unfold tB152
  rw [ptsOf_append, show 8661 + (sB152).length = 8691 from by decide +kernel]
  exact (good152.of_sub subB152).append gtB153

def tB151 : List ℕ := sB151 ++ tB152

theorem gtB151 : GoodL (ptsOf fB 8631 tB151) := by
  unfold tB151
  rw [ptsOf_append, show 8631 + (sB151).length = 8661 from by decide +kernel]
  exact (good151.of_sub subB151).append gtB152

def tB150 : List ℕ := sB150 ++ tB151

theorem gtB150 : GoodL (ptsOf fB 8601 tB150) := by
  unfold tB150
  rw [ptsOf_append, show 8601 + (sB150).length = 8631 from by decide +kernel]
  exact (good150.of_sub subB150).append gtB151

def tB149 : List ℕ := sB149 ++ tB150

theorem gtB149 : GoodL (ptsOf fB 8570 tB149) := by
  unfold tB149
  rw [ptsOf_append, show 8570 + (sB149).length = 8601 from by decide +kernel]
  exact (good149.of_sub subB149).append gtB150

def tB148 : List ℕ := sB148 ++ tB149

theorem gtB148 : GoodL (ptsOf fB 8540 tB148) := by
  unfold tB148
  rw [ptsOf_append, show 8540 + (sB148).length = 8570 from by decide +kernel]
  exact (good148.of_sub subB148).append gtB149

def tB147 : List ℕ := sB147 ++ tB148

theorem gtB147 : GoodL (ptsOf fB 8509 tB147) := by
  unfold tB147
  rw [ptsOf_append, show 8509 + (sB147).length = 8540 from by decide +kernel]
  exact (good147.of_sub subB147).append gtB148

def tB146 : List ℕ := sB146 ++ tB147

theorem gtB146 : GoodL (ptsOf fB 8478 tB146) := by
  unfold tB146
  rw [ptsOf_append, show 8478 + (sB146).length = 8509 from by decide +kernel]
  exact (good146.of_sub subB146).append gtB147

def tB145 : List ℕ := sB145 ++ tB146

theorem gtB145 : GoodL (ptsOf fB 8448 tB145) := by
  unfold tB145
  rw [ptsOf_append, show 8448 + (sB145).length = 8478 from by decide +kernel]
  exact (good145.of_sub subB145).append gtB146

def tB144 : List ℕ := sB144 ++ tB145

theorem gtB144 : GoodL (ptsOf fB 8417 tB144) := by
  unfold tB144
  rw [ptsOf_append, show 8417 + (sB144).length = 8448 from by decide +kernel]
  exact (good144.of_sub subB144).append gtB145

def tB143 : List ℕ := sB143 ++ tB144

theorem gtB143 : GoodL (ptsOf fB 8386 tB143) := by
  unfold tB143
  rw [ptsOf_append, show 8386 + (sB143).length = 8417 from by decide +kernel]
  exact (good143.of_sub subB143).append gtB144

def tB142 : List ℕ := sB142 ++ tB143

theorem gtB142 : GoodL (ptsOf fB 8354 tB142) := by
  unfold tB142
  rw [ptsOf_append, show 8354 + (sB142).length = 8386 from by decide +kernel]
  exact (good142.of_sub subB142).append gtB143

def tB141 : List ℕ := sB141 ++ tB142

theorem gtB141 : GoodL (ptsOf fB 8323 tB141) := by
  unfold tB141
  rw [ptsOf_append, show 8323 + (sB141).length = 8354 from by decide +kernel]
  exact (good141.of_sub subB141).append gtB142

def tB140 : List ℕ := sB140 ++ tB141

theorem gtB140 : GoodL (ptsOf fB 8292 tB140) := by
  unfold tB140
  rw [ptsOf_append, show 8292 + (sB140).length = 8323 from by decide +kernel]
  exact (good140.of_sub subB140).append gtB141

def tB139 : List ℕ := sB139 ++ tB140

theorem gtB139 : GoodL (ptsOf fB 8260 tB139) := by
  unfold tB139
  rw [ptsOf_append, show 8260 + (sB139).length = 8292 from by decide +kernel]
  exact (good139.of_sub subB139).append gtB140

def tB138 : List ℕ := sB138 ++ tB139

theorem gtB138 : GoodL (ptsOf fB 8229 tB138) := by
  unfold tB138
  rw [ptsOf_append, show 8229 + (sB138).length = 8260 from by decide +kernel]
  exact (good138.of_sub subB138).append gtB139

def tB137 : List ℕ := sB137 ++ tB138

theorem gtB137 : GoodL (ptsOf fB 8197 tB137) := by
  unfold tB137
  rw [ptsOf_append, show 8197 + (sB137).length = 8229 from by decide +kernel]
  exact (good137.of_sub subB137).append gtB138

def tB136 : List ℕ := sB136 ++ tB137

theorem gtB136 : GoodL (ptsOf fB 8165 tB136) := by
  unfold tB136
  rw [ptsOf_append, show 8165 + (sB136).length = 8197 from by decide +kernel]
  exact (good136.of_sub subB136).append gtB137

def tB135 : List ℕ := sB135 ++ tB136

theorem gtB135 : GoodL (ptsOf fB 8133 tB135) := by
  unfold tB135
  rw [ptsOf_append, show 8133 + (sB135).length = 8165 from by decide +kernel]
  exact (good135.of_sub subB135).append gtB136

def tB134 : List ℕ := sB134 ++ tB135

theorem gtB134 : GoodL (ptsOf fB 8100 tB134) := by
  unfold tB134
  rw [ptsOf_append, show 8100 + (sB134).length = 8133 from by decide +kernel]
  exact (good134.of_sub subB134).append gtB135

def tB133 : List ℕ := sB133 ++ tB134

theorem gtB133 : GoodL (ptsOf fB 8068 tB133) := by
  unfold tB133
  rw [ptsOf_append, show 8068 + (sB133).length = 8100 from by decide +kernel]
  exact (good133.of_sub subB133).append gtB134

def tB132 : List ℕ := sB132 ++ tB133

theorem gtB132 : GoodL (ptsOf fB 8036 tB132) := by
  unfold tB132
  rw [ptsOf_append, show 8036 + (sB132).length = 8068 from by decide +kernel]
  exact (good132.of_sub subB132).append gtB133

def tB131 : List ℕ := sB131 ++ tB132

theorem gtB131 : GoodL (ptsOf fB 8003 tB131) := by
  unfold tB131
  rw [ptsOf_append, show 8003 + (sB131).length = 8036 from by decide +kernel]
  exact (good131.of_sub subB131).append gtB132

def tB130 : List ℕ := sB130 ++ tB131

theorem gtB130 : GoodL (ptsOf fB 7970 tB130) := by
  unfold tB130
  rw [ptsOf_append, show 7970 + (sB130).length = 8003 from by decide +kernel]
  exact (good130.of_sub subB130).append gtB131

def tB129 : List ℕ := sB129 ++ tB130

theorem gtB129 : GoodL (ptsOf fB 7938 tB129) := by
  unfold tB129
  rw [ptsOf_append, show 7938 + (sB129).length = 7970 from by decide +kernel]
  exact (good129.of_sub subB129).append gtB130

def tB128 : List ℕ := sB128 ++ tB129

theorem gtB128 : GoodL (ptsOf fB 7905 tB128) := by
  unfold tB128
  rw [ptsOf_append, show 7905 + (sB128).length = 7938 from by decide +kernel]
  exact (good128.of_sub subB128).append gtB129

def tB127 : List ℕ := sB127 ++ tB128

theorem gtB127 : GoodL (ptsOf fB 7872 tB127) := by
  unfold tB127
  rw [ptsOf_append, show 7872 + (sB127).length = 7905 from by decide +kernel]
  exact (good127.of_sub subB127).append gtB128

def tB126 : List ℕ := sB126 ++ tB127

theorem gtB126 : GoodL (ptsOf fB 7838 tB126) := by
  unfold tB126
  rw [ptsOf_append, show 7838 + (sB126).length = 7872 from by decide +kernel]
  exact (good126.of_sub subB126).append gtB127

def tB125 : List ℕ := sB125 ++ tB126

theorem gtB125 : GoodL (ptsOf fB 7805 tB125) := by
  unfold tB125
  rw [ptsOf_append, show 7805 + (sB125).length = 7838 from by decide +kernel]
  exact (good125.of_sub subB125).append gtB126

def tB124 : List ℕ := sB124 ++ tB125

theorem gtB124 : GoodL (ptsOf fB 7771 tB124) := by
  unfold tB124
  rw [ptsOf_append, show 7771 + (sB124).length = 7805 from by decide +kernel]
  exact (good124.of_sub subB124).append gtB125

def tB123 : List ℕ := sB123 ++ tB124

theorem gtB123 : GoodL (ptsOf fB 7738 tB123) := by
  unfold tB123
  rw [ptsOf_append, show 7738 + (sB123).length = 7771 from by decide +kernel]
  exact (good123.of_sub subB123).append gtB124

def tB122 : List ℕ := sB122 ++ tB123

theorem gtB122 : GoodL (ptsOf fB 7704 tB122) := by
  unfold tB122
  rw [ptsOf_append, show 7704 + (sB122).length = 7738 from by decide +kernel]
  exact (good122.of_sub subB122).append gtB123

def tB121 : List ℕ := sB121 ++ tB122

theorem gtB121 : GoodL (ptsOf fB 7670 tB121) := by
  unfold tB121
  rw [ptsOf_append, show 7670 + (sB121).length = 7704 from by decide +kernel]
  exact (good121.of_sub subB121).append gtB122

def tB120 : List ℕ := sB120 ++ tB121

theorem gtB120 : GoodL (ptsOf fB 7636 tB120) := by
  unfold tB120
  rw [ptsOf_append, show 7636 + (sB120).length = 7670 from by decide +kernel]
  exact (good120.of_sub subB120).append gtB121

def tB119 : List ℕ := sB119 ++ tB120

theorem gtB119 : GoodL (ptsOf fB 7601 tB119) := by
  unfold tB119
  rw [ptsOf_append, show 7601 + (sB119).length = 7636 from by decide +kernel]
  exact (good119.of_sub subB119).append gtB120

def tB118 : List ℕ := sB118 ++ tB119

theorem gtB118 : GoodL (ptsOf fB 7567 tB118) := by
  unfold tB118
  rw [ptsOf_append, show 7567 + (sB118).length = 7601 from by decide +kernel]
  exact (good118.of_sub subB118).append gtB119

def tB117 : List ℕ := sB117 ++ tB118

theorem gtB117 : GoodL (ptsOf fB 7532 tB117) := by
  unfold tB117
  rw [ptsOf_append, show 7532 + (sB117).length = 7567 from by decide +kernel]
  exact (good117.of_sub subB117).append gtB118

def tB116 : List ℕ := sB116 ++ tB117

theorem gtB116 : GoodL (ptsOf fB 7498 tB116) := by
  unfold tB116
  rw [ptsOf_append, show 7498 + (sB116).length = 7532 from by decide +kernel]
  exact (good116.of_sub subB116).append gtB117

def tB115 : List ℕ := sB115 ++ tB116

theorem gtB115 : GoodL (ptsOf fB 7463 tB115) := by
  unfold tB115
  rw [ptsOf_append, show 7463 + (sB115).length = 7498 from by decide +kernel]
  exact (good115.of_sub subB115).append gtB116

def tB114 : List ℕ := sB114 ++ tB115

theorem gtB114 : GoodL (ptsOf fB 7428 tB114) := by
  unfold tB114
  rw [ptsOf_append, show 7428 + (sB114).length = 7463 from by decide +kernel]
  exact (good114.of_sub subB114).append gtB115

def tB113 : List ℕ := sB113 ++ tB114

theorem gtB113 : GoodL (ptsOf fB 7392 tB113) := by
  unfold tB113
  rw [ptsOf_append, show 7392 + (sB113).length = 7428 from by decide +kernel]
  exact (good113.of_sub subB113).append gtB114

def tB112 : List ℕ := sB112 ++ tB113

theorem gtB112 : GoodL (ptsOf fB 7357 tB112) := by
  unfold tB112
  rw [ptsOf_append, show 7357 + (sB112).length = 7392 from by decide +kernel]
  exact (good112.of_sub subB112).append gtB113

def tB111 : List ℕ := sB111 ++ tB112

theorem gtB111 : GoodL (ptsOf fB 7321 tB111) := by
  unfold tB111
  rw [ptsOf_append, show 7321 + (sB111).length = 7357 from by decide +kernel]
  exact (good111.of_sub subB111).append gtB112

def tB110 : List ℕ := sB110 ++ tB111

theorem gtB110 : GoodL (ptsOf fB 7286 tB110) := by
  unfold tB110
  rw [ptsOf_append, show 7286 + (sB110).length = 7321 from by decide +kernel]
  exact (good110.of_sub subB110).append gtB111

def tB109 : List ℕ := sB109 ++ tB110

theorem gtB109 : GoodL (ptsOf fB 7250 tB109) := by
  unfold tB109
  rw [ptsOf_append, show 7250 + (sB109).length = 7286 from by decide +kernel]
  exact (good109.of_sub subB109).append gtB110

def tB108 : List ℕ := sB108 ++ tB109

theorem gtB108 : GoodL (ptsOf fB 7214 tB108) := by
  unfold tB108
  rw [ptsOf_append, show 7214 + (sB108).length = 7250 from by decide +kernel]
  exact (good108.of_sub subB108).append gtB109

def tB107 : List ℕ := sB107 ++ tB108

theorem gtB107 : GoodL (ptsOf fB 7177 tB107) := by
  unfold tB107
  rw [ptsOf_append, show 7177 + (sB107).length = 7214 from by decide +kernel]
  exact (good107.of_sub subB107).append gtB108

def tB106 : List ℕ := sB106 ++ tB107

theorem gtB106 : GoodL (ptsOf fB 7141 tB106) := by
  unfold tB106
  rw [ptsOf_append, show 7141 + (sB106).length = 7177 from by decide +kernel]
  exact (good106.of_sub subB106).append gtB107

def tB105 : List ℕ := sB105 ++ tB106

theorem gtB105 : GoodL (ptsOf fB 7104 tB105) := by
  unfold tB105
  rw [ptsOf_append, show 7104 + (sB105).length = 7141 from by decide +kernel]
  exact (good105.of_sub subB105).append gtB106

def tB104 : List ℕ := sB104 ++ tB105

theorem gtB104 : GoodL (ptsOf fB 7067 tB104) := by
  unfold tB104
  rw [ptsOf_append, show 7067 + (sB104).length = 7104 from by decide +kernel]
  exact (good104.of_sub subB104).append gtB105

def tB103 : List ℕ := sB103 ++ tB104

theorem gtB103 : GoodL (ptsOf fB 7030 tB103) := by
  unfold tB103
  rw [ptsOf_append, show 7030 + (sB103).length = 7067 from by decide +kernel]
  exact (good103.of_sub subB103).append gtB104

def tB102 : List ℕ := sB102 ++ tB103

theorem gtB102 : GoodL (ptsOf fB 6993 tB102) := by
  unfold tB102
  rw [ptsOf_append, show 6993 + (sB102).length = 7030 from by decide +kernel]
  exact (good102.of_sub subB102).append gtB103

def tB101 : List ℕ := sB101 ++ tB102

theorem gtB101 : GoodL (ptsOf fB 6955 tB101) := by
  unfold tB101
  rw [ptsOf_append, show 6955 + (sB101).length = 6993 from by decide +kernel]
  exact (good101.of_sub subB101).append gtB102

def tB100 : List ℕ := sB100 ++ tB101

theorem gtB100 : GoodL (ptsOf fB 6918 tB100) := by
  unfold tB100
  rw [ptsOf_append, show 6918 + (sB100).length = 6955 from by decide +kernel]
  exact (good100.of_sub subB100).append gtB101

def tB99 : List ℕ := sB99 ++ tB100

theorem gtB99 : GoodL (ptsOf fB 6880 tB99) := by
  unfold tB99
  rw [ptsOf_append, show 6880 + (sB99).length = 6918 from by decide +kernel]
  exact (good99.of_sub subB99).append gtB100

def tB98 : List ℕ := sB98 ++ tB99

theorem gtB98 : GoodL (ptsOf fB 6842 tB98) := by
  unfold tB98
  rw [ptsOf_append, show 6842 + (sB98).length = 6880 from by decide +kernel]
  exact (good98.of_sub subB98).append gtB99

def tB97 : List ℕ := sB97 ++ tB98

theorem gtB97 : GoodL (ptsOf fB 6803 tB97) := by
  unfold tB97
  rw [ptsOf_append, show 6803 + (sB97).length = 6842 from by decide +kernel]
  exact (good97.of_sub subB97).append gtB98

def tB96 : List ℕ := sB96 ++ tB97

theorem gtB96 : GoodL (ptsOf fB 6765 tB96) := by
  unfold tB96
  rw [ptsOf_append, show 6765 + (sB96).length = 6803 from by decide +kernel]
  exact (good96.of_sub subB96).append gtB97

def tB95 : List ℕ := sB95 ++ tB96

theorem gtB95 : GoodL (ptsOf fB 6726 tB95) := by
  unfold tB95
  rw [ptsOf_append, show 6726 + (sB95).length = 6765 from by decide +kernel]
  exact (good95.of_sub subB95).append gtB96

def tB94 : List ℕ := sB94 ++ tB95

theorem gtB94 : GoodL (ptsOf fB 6687 tB94) := by
  unfold tB94
  rw [ptsOf_append, show 6687 + (sB94).length = 6726 from by decide +kernel]
  exact (good94.of_sub subB94).append gtB95

def tB93 : List ℕ := sB93 ++ tB94

theorem gtB93 : GoodL (ptsOf fB 6648 tB93) := by
  unfold tB93
  rw [ptsOf_append, show 6648 + (sB93).length = 6687 from by decide +kernel]
  exact (good93.of_sub subB93).append gtB94

def tB92 : List ℕ := sB92 ++ tB93

theorem gtB92 : GoodL (ptsOf fB 6609 tB92) := by
  unfold tB92
  rw [ptsOf_append, show 6609 + (sB92).length = 6648 from by decide +kernel]
  exact (good92.of_sub subB92).append gtB93

def tB91 : List ℕ := sB91 ++ tB92

theorem gtB91 : GoodL (ptsOf fB 6569 tB91) := by
  unfold tB91
  rw [ptsOf_append, show 6569 + (sB91).length = 6609 from by decide +kernel]
  exact (good91.of_sub subB91).append gtB92

def tB90 : List ℕ := sB90 ++ tB91

theorem gtB90 : GoodL (ptsOf fB 6529 tB90) := by
  unfold tB90
  rw [ptsOf_append, show 6529 + (sB90).length = 6569 from by decide +kernel]
  exact (good90.of_sub subB90).append gtB91

def tB89 : List ℕ := sB89 ++ tB90

theorem gtB89 : GoodL (ptsOf fB 6489 tB89) := by
  unfold tB89
  rw [ptsOf_append, show 6489 + (sB89).length = 6529 from by decide +kernel]
  exact (good89.of_sub subB89).append gtB90

def tB88 : List ℕ := sB88 ++ tB89

theorem gtB88 : GoodL (ptsOf fB 6449 tB88) := by
  unfold tB88
  rw [ptsOf_append, show 6449 + (sB88).length = 6489 from by decide +kernel]
  exact (good88.of_sub subB88).append gtB89

def tB87 : List ℕ := sB87 ++ tB88

theorem gtB87 : GoodL (ptsOf fB 6408 tB87) := by
  unfold tB87
  rw [ptsOf_append, show 6408 + (sB87).length = 6449 from by decide +kernel]
  exact (good87.of_sub subB87).append gtB88

def tB86 : List ℕ := sB86 ++ tB87

theorem gtB86 : GoodL (ptsOf fB 6367 tB86) := by
  unfold tB86
  rw [ptsOf_append, show 6367 + (sB86).length = 6408 from by decide +kernel]
  exact (good86.of_sub subB86).append gtB87

def tB85 : List ℕ := sB85 ++ tB86

theorem gtB85 : GoodL (ptsOf fB 6326 tB85) := by
  unfold tB85
  rw [ptsOf_append, show 6326 + (sB85).length = 6367 from by decide +kernel]
  exact (good85.of_sub subB85).append gtB86

def tB84 : List ℕ := sB84 ++ tB85

theorem gtB84 : GoodL (ptsOf fB 6285 tB84) := by
  unfold tB84
  rw [ptsOf_append, show 6285 + (sB84).length = 6326 from by decide +kernel]
  exact (good84.of_sub subB84).append gtB85

def tB83 : List ℕ := sB83 ++ tB84

theorem gtB83 : GoodL (ptsOf fB 6243 tB83) := by
  unfold tB83
  rw [ptsOf_append, show 6243 + (sB83).length = 6285 from by decide +kernel]
  exact (good83.of_sub subB83).append gtB84

def tB82 : List ℕ := sB82 ++ tB83

theorem gtB82 : GoodL (ptsOf fB 6201 tB82) := by
  unfold tB82
  rw [ptsOf_append, show 6201 + (sB82).length = 6243 from by decide +kernel]
  exact (good82.of_sub subB82).append gtB83

def tB81 : List ℕ := sB81 ++ tB82

theorem gtB81 : GoodL (ptsOf fB 6159 tB81) := by
  unfold tB81
  rw [ptsOf_append, show 6159 + (sB81).length = 6201 from by decide +kernel]
  exact (good81.of_sub subB81).append gtB82

def tB80 : List ℕ := sB80 ++ tB81

theorem gtB80 : GoodL (ptsOf fB 6116 tB80) := by
  unfold tB80
  rw [ptsOf_append, show 6116 + (sB80).length = 6159 from by decide +kernel]
  exact (good80.of_sub subB80).append gtB81

def tB79 : List ℕ := sB79 ++ tB80

theorem gtB79 : GoodL (ptsOf fB 6073 tB79) := by
  unfold tB79
  rw [ptsOf_append, show 6073 + (sB79).length = 6116 from by decide +kernel]
  exact (good79.of_sub subB79).append gtB80

def tB78 : List ℕ := sB78 ++ tB79

theorem gtB78 : GoodL (ptsOf fB 6030 tB78) := by
  unfold tB78
  rw [ptsOf_append, show 6030 + (sB78).length = 6073 from by decide +kernel]
  exact (good78.of_sub subB78).append gtB79

def tB77 : List ℕ := sB77 ++ tB78

theorem gtB77 : GoodL (ptsOf fB 5987 tB77) := by
  unfold tB77
  rw [ptsOf_append, show 5987 + (sB77).length = 6030 from by decide +kernel]
  exact (good77.of_sub subB77).append gtB78

def tB76 : List ℕ := sB76 ++ tB77

theorem gtB76 : GoodL (ptsOf fB 5943 tB76) := by
  unfold tB76
  rw [ptsOf_append, show 5943 + (sB76).length = 5987 from by decide +kernel]
  exact (good76.of_sub subB76).append gtB77

def tB75 : List ℕ := sB75 ++ tB76

theorem gtB75 : GoodL (ptsOf fB 5899 tB75) := by
  unfold tB75
  rw [ptsOf_append, show 5899 + (sB75).length = 5943 from by decide +kernel]
  exact (good75.of_sub subB75).append gtB76

def tB74 : List ℕ := sB74 ++ tB75

theorem gtB74 : GoodL (ptsOf fB 5854 tB74) := by
  unfold tB74
  rw [ptsOf_append, show 5854 + (sB74).length = 5899 from by decide +kernel]
  exact (good74.of_sub subB74).append gtB75

def tB73 : List ℕ := sB73 ++ tB74

theorem gtB73 : GoodL (ptsOf fB 5809 tB73) := by
  unfold tB73
  rw [ptsOf_append, show 5809 + (sB73).length = 5854 from by decide +kernel]
  exact (good73.of_sub subB73).append gtB74

def tB72 : List ℕ := sB72 ++ tB73

theorem gtB72 : GoodL (ptsOf fB 5764 tB72) := by
  unfold tB72
  rw [ptsOf_append, show 5764 + (sB72).length = 5809 from by decide +kernel]
  exact (good72.of_sub subB72).append gtB73

def tB71 : List ℕ := sB71 ++ tB72

theorem gtB71 : GoodL (ptsOf fB 5718 tB71) := by
  unfold tB71
  rw [ptsOf_append, show 5718 + (sB71).length = 5764 from by decide +kernel]
  exact (good71.of_sub subB71).append gtB72

def tB70 : List ℕ := sB70 ++ tB71

theorem gtB70 : GoodL (ptsOf fB 5672 tB70) := by
  unfold tB70
  rw [ptsOf_append, show 5672 + (sB70).length = 5718 from by decide +kernel]
  exact (good70.of_sub subB70).append gtB71

def tB69 : List ℕ := sB69 ++ tB70

theorem gtB69 : GoodL (ptsOf fB 5626 tB69) := by
  unfold tB69
  rw [ptsOf_append, show 5626 + (sB69).length = 5672 from by decide +kernel]
  exact (good69.of_sub subB69).append gtB70

def tB68 : List ℕ := sB68 ++ tB69

theorem gtB68 : GoodL (ptsOf fB 5579 tB68) := by
  unfold tB68
  rw [ptsOf_append, show 5579 + (sB68).length = 5626 from by decide +kernel]
  exact (good68.of_sub subB68).append gtB69

def tB67 : List ℕ := sB67 ++ tB68

theorem gtB67 : GoodL (ptsOf fB 5532 tB67) := by
  unfold tB67
  rw [ptsOf_append, show 5532 + (sB67).length = 5579 from by decide +kernel]
  exact (good67.of_sub subB67).append gtB68

def tB66 : List ℕ := sB66 ++ tB67

theorem gtB66 : GoodL (ptsOf fB 5485 tB66) := by
  unfold tB66
  rw [ptsOf_append, show 5485 + (sB66).length = 5532 from by decide +kernel]
  exact (good66.of_sub subB66).append gtB67

def tB65 : List ℕ := sB65 ++ tB66

theorem gtB65 : GoodL (ptsOf fB 5437 tB65) := by
  unfold tB65
  rw [ptsOf_append, show 5437 + (sB65).length = 5485 from by decide +kernel]
  exact (good65.of_sub subB65).append gtB66

def tB64 : List ℕ := sB64 ++ tB65

theorem gtB64 : GoodL (ptsOf fB 5389 tB64) := by
  unfold tB64
  rw [ptsOf_append, show 5389 + (sB64).length = 5437 from by decide +kernel]
  exact (good64.of_sub subB64).append gtB65

def tB63 : List ℕ := sB63 ++ tB64

theorem gtB63 : GoodL (ptsOf fB 5340 tB63) := by
  unfold tB63
  rw [ptsOf_append, show 5340 + (sB63).length = 5389 from by decide +kernel]
  exact (good63.of_sub subB63).append gtB64

def tB62 : List ℕ := sB62 ++ tB63

theorem gtB62 : GoodL (ptsOf fB 5291 tB62) := by
  unfold tB62
  rw [ptsOf_append, show 5291 + (sB62).length = 5340 from by decide +kernel]
  exact (good62.of_sub subB62).append gtB63

def tB61 : List ℕ := sB61 ++ tB62

theorem gtB61 : GoodL (ptsOf fB 5242 tB61) := by
  unfold tB61
  rw [ptsOf_append, show 5242 + (sB61).length = 5291 from by decide +kernel]
  exact (good61.of_sub subB61).append gtB62

def tB60 : List ℕ := sB60 ++ tB61

theorem gtB60 : GoodL (ptsOf fB 5192 tB60) := by
  unfold tB60
  rw [ptsOf_append, show 5192 + (sB60).length = 5242 from by decide +kernel]
  exact (good60.of_sub subB60).append gtB61

def tB59 : List ℕ := sB59 ++ tB60

theorem gtB59 : GoodL (ptsOf fB 5141 tB59) := by
  unfold tB59
  rw [ptsOf_append, show 5141 + (sB59).length = 5192 from by decide +kernel]
  exact (good59.of_sub subB59).append gtB60

def tB58 : List ℕ := sB58 ++ tB59

theorem gtB58 : GoodL (ptsOf fB 5090 tB58) := by
  unfold tB58
  rw [ptsOf_append, show 5090 + (sB58).length = 5141 from by decide +kernel]
  exact (good58.of_sub subB58).append gtB59

def tB57 : List ℕ := sB57 ++ tB58

theorem gtB57 : GoodL (ptsOf fB 5039 tB57) := by
  unfold tB57
  rw [ptsOf_append, show 5039 + (sB57).length = 5090 from by decide +kernel]
  exact (good57.of_sub subB57).append gtB58

def tB56 : List ℕ := sB56 ++ tB57

theorem gtB56 : GoodL (ptsOf fB 4986 tB56) := by
  unfold tB56
  rw [ptsOf_append, show 4986 + (sB56).length = 5039 from by decide +kernel]
  exact (good56.of_sub subB56).append gtB57

def tB55 : List ℕ := sB55 ++ tB56

theorem gtB55 : GoodL (ptsOf fB 4934 tB55) := by
  unfold tB55
  rw [ptsOf_append, show 4934 + (sB55).length = 4986 from by decide +kernel]
  exact (good55.of_sub subB55).append gtB56

def tB54 : List ℕ := sB54 ++ tB55

theorem gtB54 : GoodL (ptsOf fB 4881 tB54) := by
  unfold tB54
  rw [ptsOf_append, show 4881 + (sB54).length = 4934 from by decide +kernel]
  exact (good54.of_sub subB54).append gtB55

def tB53 : List ℕ := sB53 ++ tB54

theorem gtB53 : GoodL (ptsOf fB 4827 tB53) := by
  unfold tB53
  rw [ptsOf_append, show 4827 + (sB53).length = 4881 from by decide +kernel]
  exact (good53.of_sub subB53).append gtB54

def tB52 : List ℕ := sB52 ++ tB53

theorem gtB52 : GoodL (ptsOf fB 4773 tB52) := by
  unfold tB52
  rw [ptsOf_append, show 4773 + (sB52).length = 4827 from by decide +kernel]
  exact (good52.of_sub subB52).append gtB53

def tB51 : List ℕ := sB51 ++ tB52

theorem gtB51 : GoodL (ptsOf fB 4717 tB51) := by
  unfold tB51
  rw [ptsOf_append, show 4717 + (sB51).length = 4773 from by decide +kernel]
  exact (good51.of_sub subB51).append gtB52

def tB50 : List ℕ := sB50 ++ tB51

theorem gtB50 : GoodL (ptsOf fB 4661 tB50) := by
  unfold tB50
  rw [ptsOf_append, show 4661 + (sB50).length = 4717 from by decide +kernel]
  exact (good50.of_sub subB50).append gtB51

def tB49 : List ℕ := sB49 ++ tB50

theorem gtB49 : GoodL (ptsOf fB 4605 tB49) := by
  unfold tB49
  rw [ptsOf_append, show 4605 + (sB49).length = 4661 from by decide +kernel]
  exact (good49.of_sub subB49).append gtB50

def tB48 : List ℕ := sB48 ++ tB49

theorem gtB48 : GoodL (ptsOf fB 4548 tB48) := by
  unfold tB48
  rw [ptsOf_append, show 4548 + (sB48).length = 4605 from by decide +kernel]
  exact (good48.of_sub subB48).append gtB49

def tB47 : List ℕ := sB47 ++ tB48

theorem gtB47 : GoodL (ptsOf fB 4490 tB47) := by
  unfold tB47
  rw [ptsOf_append, show 4490 + (sB47).length = 4548 from by decide +kernel]
  exact (good47.of_sub subB47).append gtB48

def tB46 : List ℕ := sB46 ++ tB47

theorem gtB46 : GoodL (ptsOf fB 4431 tB46) := by
  unfold tB46
  rw [ptsOf_append, show 4431 + (sB46).length = 4490 from by decide +kernel]
  exact (good46.of_sub subB46).append gtB47

def tB45 : List ℕ := sB45 ++ tB46

theorem gtB45 : GoodL (ptsOf fB 4372 tB45) := by
  unfold tB45
  rw [ptsOf_append, show 4372 + (sB45).length = 4431 from by decide +kernel]
  exact (good45.of_sub subB45).append gtB46

def tB44 : List ℕ := sB44 ++ tB45

theorem gtB44 : GoodL (ptsOf fB 4312 tB44) := by
  unfold tB44
  rw [ptsOf_append, show 4312 + (sB44).length = 4372 from by decide +kernel]
  exact (good44.of_sub subB44).append gtB45

def tB43 : List ℕ := sB43 ++ tB44

theorem gtB43 : GoodL (ptsOf fB 4251 tB43) := by
  unfold tB43
  rw [ptsOf_append, show 4251 + (sB43).length = 4312 from by decide +kernel]
  exact (good43.of_sub subB43).append gtB44

def tB42 : List ℕ := sB42 ++ tB43

theorem gtB42 : GoodL (ptsOf fB 4189 tB42) := by
  unfold tB42
  rw [ptsOf_append, show 4189 + (sB42).length = 4251 from by decide +kernel]
  exact (good42.of_sub subB42).append gtB43

def tB41 : List ℕ := sB41 ++ tB42

theorem gtB41 : GoodL (ptsOf fB 4126 tB41) := by
  unfold tB41
  rw [ptsOf_append, show 4126 + (sB41).length = 4189 from by decide +kernel]
  exact (good41.of_sub subB41).append gtB42

def tB40 : List ℕ := sB40 ++ tB41

theorem gtB40 : GoodL (ptsOf fB 4062 tB40) := by
  unfold tB40
  rw [ptsOf_append, show 4062 + (sB40).length = 4126 from by decide +kernel]
  exact (good40.of_sub subB40).append gtB41

def tB39 : List ℕ := sB39 ++ tB40

theorem gtB39 : GoodL (ptsOf fB 3997 tB39) := by
  unfold tB39
  rw [ptsOf_append, show 3997 + (sB39).length = 4062 from by decide +kernel]
  exact (good39.of_sub subB39).append gtB40

def tB38 : List ℕ := sB38 ++ tB39

theorem gtB38 : GoodL (ptsOf fB 3931 tB38) := by
  unfold tB38
  rw [ptsOf_append, show 3931 + (sB38).length = 3997 from by decide +kernel]
  exact (good38.of_sub subB38).append gtB39

def tB37 : List ℕ := sB37 ++ tB38

theorem gtB37 : GoodL (ptsOf fB 3864 tB37) := by
  unfold tB37
  rw [ptsOf_append, show 3864 + (sB37).length = 3931 from by decide +kernel]
  exact (good37.of_sub subB37).append gtB38

def tB36 : List ℕ := sB36 ++ tB37

theorem gtB36 : GoodL (ptsOf fB 3796 tB36) := by
  unfold tB36
  rw [ptsOf_append, show 3796 + (sB36).length = 3864 from by decide +kernel]
  exact (good36.of_sub subB36).append gtB37

def tB35 : List ℕ := sB35 ++ tB36

theorem gtB35 : GoodL (ptsOf fB 3726 tB35) := by
  unfold tB35
  rw [ptsOf_append, show 3726 + (sB35).length = 3796 from by decide +kernel]
  exact (good35.of_sub subB35).append gtB36

def tB34 : List ℕ := sB34 ++ tB35

theorem gtB34 : GoodL (ptsOf fB 3655 tB34) := by
  unfold tB34
  rw [ptsOf_append, show 3655 + (sB34).length = 3726 from by decide +kernel]
  exact (good34.of_sub subB34).append gtB35

def tB33 : List ℕ := sB33 ++ tB34

theorem gtB33 : GoodL (ptsOf fB 3583 tB33) := by
  unfold tB33
  rw [ptsOf_append, show 3583 + (sB33).length = 3655 from by decide +kernel]
  exact (good33.of_sub subB33).append gtB34

def tB32 : List ℕ := sB32 ++ tB33

theorem gtB32 : GoodL (ptsOf fB 3510 tB32) := by
  unfold tB32
  rw [ptsOf_append, show 3510 + (sB32).length = 3583 from by decide +kernel]
  exact (good32.of_sub subB32).append gtB33

def tB31 : List ℕ := sB31 ++ tB32

theorem gtB31 : GoodL (ptsOf fB 3435 tB31) := by
  unfold tB31
  rw [ptsOf_append, show 3435 + (sB31).length = 3510 from by decide +kernel]
  exact (good31.of_sub subB31).append gtB32

def tB30 : List ℕ := sB30 ++ tB31

theorem gtB30 : GoodL (ptsOf fB 3358 tB30) := by
  unfold tB30
  rw [ptsOf_append, show 3358 + (sB30).length = 3435 from by decide +kernel]
  exact (good30.of_sub subB30).append gtB31

def tB29 : List ℕ := sB29 ++ tB30

theorem gtB29 : GoodL (ptsOf fB 3279 tB29) := by
  unfold tB29
  rw [ptsOf_append, show 3279 + (sB29).length = 3358 from by decide +kernel]
  exact (good29.of_sub subB29).append gtB30

def tB28 : List ℕ := sB28 ++ tB29

theorem gtB28 : GoodL (ptsOf fB 3198 tB28) := by
  unfold tB28
  rw [ptsOf_append, show 3198 + (sB28).length = 3279 from by decide +kernel]
  exact (good28.of_sub subB28).append gtB29

def tB27 : List ℕ := sB27 ++ tB28

theorem gtB27 : GoodL (ptsOf fB 3115 tB27) := by
  unfold tB27
  rw [ptsOf_append, show 3115 + (sB27).length = 3198 from by decide +kernel]
  exact (good27.of_sub subB27).append gtB28

def tB26 : List ℕ := sB26 ++ tB27

theorem gtB26 : GoodL (ptsOf fB 3030 tB26) := by
  unfold tB26
  rw [ptsOf_append, show 3030 + (sB26).length = 3115 from by decide +kernel]
  exact (good26.of_sub subB26).append gtB27

def tB25 : List ℕ := sB25 ++ tB26

theorem gtB25 : GoodL (ptsOf fB 2942 tB25) := by
  unfold tB25
  rw [ptsOf_append, show 2942 + (sB25).length = 3030 from by decide +kernel]
  exact (good25.of_sub subB25).append gtB26

def tB24 : List ℕ := sB24 ++ tB25

theorem gtB24 : GoodL (ptsOf fB 2852 tB24) := by
  unfold tB24
  rw [ptsOf_append, show 2852 + (sB24).length = 2942 from by decide +kernel]
  exact (good24.of_sub subB24).append gtB25

def tB23 : List ℕ := sB23 ++ tB24

theorem gtB23 : GoodL (ptsOf fB 2759 tB23) := by
  unfold tB23
  rw [ptsOf_append, show 2759 + (sB23).length = 2852 from by decide +kernel]
  exact (good23.of_sub subB23).append gtB24

def tB22 : List ℕ := sB22 ++ tB23

theorem gtB22 : GoodL (ptsOf fB 2663 tB22) := by
  unfold tB22
  rw [ptsOf_append, show 2663 + (sB22).length = 2759 from by decide +kernel]
  exact (good22.of_sub subB22).append gtB23

def tB21 : List ℕ := sB21 ++ tB22

theorem gtB21 : GoodL (ptsOf fB 2563 tB21) := by
  unfold tB21
  rw [ptsOf_append, show 2563 + (sB21).length = 2663 from by decide +kernel]
  exact (good21.of_sub subB21).append gtB22

def tB20 : List ℕ := sB20 ++ tB21

theorem gtB20 : GoodL (ptsOf fB 2459 tB20) := by
  unfold tB20
  rw [ptsOf_append, show 2459 + (sB20).length = 2563 from by decide +kernel]
  exact (good20.of_sub subB20).append gtB21

def tB19 : List ℕ := sB19 ++ tB20

theorem gtB19 : GoodL (ptsOf fB 2350 tB19) := by
  unfold tB19
  rw [ptsOf_append, show 2350 + (sB19).length = 2459 from by decide +kernel]
  exact (good19.of_sub subB19).append gtB20

def tB18 : List ℕ := sB18 ++ tB19

theorem gtB18 : GoodL (ptsOf fB 2236 tB18) := by
  unfold tB18
  rw [ptsOf_append, show 2236 + (sB18).length = 2350 from by decide +kernel]
  exact (good18.of_sub subB18).append gtB19

def tB17 : List ℕ := sB17 ++ tB18

theorem gtB17 : GoodL (ptsOf fB 2116 tB17) := by
  unfold tB17
  rw [ptsOf_append, show 2116 + (sB17).length = 2236 from by decide +kernel]
  exact (good17.of_sub subB17).append gtB18

def tB16 : List ℕ := sB16 ++ tB17

theorem gtB16 : GoodL (ptsOf fB 1991 tB16) := by
  unfold tB16
  rw [ptsOf_append, show 1991 + (sB16).length = 2116 from by decide +kernel]
  exact (good16.of_sub subB16).append gtB17

def tB15 : List ℕ := sB15 ++ tB16

theorem gtB15 : GoodL (ptsOf fB 1867 tB15) := by
  unfold tB15
  rw [ptsOf_append, show 1867 + (sB15).length = 1991 from by decide +kernel]
  exact (good15.of_sub subB15).append gtB16

def tB14 : List ℕ := sB14 ++ tB15

theorem gtB14 : GoodL (ptsOf fB 1743 tB14) := by
  unfold tB14
  rw [ptsOf_append, show 1743 + (sB14).length = 1867 from by decide +kernel]
  exact (good14.of_sub subB14).append gtB15

def tB13 : List ℕ := sB13 ++ tB14

theorem gtB13 : GoodL (ptsOf fB 1619 tB13) := by
  unfold tB13
  rw [ptsOf_append, show 1619 + (sB13).length = 1743 from by decide +kernel]
  exact (good13.of_sub subB13).append gtB14

def tB12 : List ℕ := sB12 ++ tB13

theorem gtB12 : GoodL (ptsOf fB 1494 tB12) := by
  unfold tB12
  rw [ptsOf_append, show 1494 + (sB12).length = 1619 from by decide +kernel]
  exact (good12.of_sub subB12).append gtB13

def tB11 : List ℕ := sB11 ++ tB12

theorem gtB11 : GoodL (ptsOf fB 1370 tB11) := by
  unfold tB11
  rw [ptsOf_append, show 1370 + (sB11).length = 1494 from by decide +kernel]
  exact (good11.of_sub subB11).append gtB12

def tB10 : List ℕ := sB10 ++ tB11

theorem gtB10 : GoodL (ptsOf fB 1246 tB10) := by
  unfold tB10
  rw [ptsOf_append, show 1246 + (sB10).length = 1370 from by decide +kernel]
  exact (good10.of_sub subB10).append gtB11

def tB9 : List ℕ := sB9 ++ tB10

theorem gtB9 : GoodL (ptsOf fB 1121 tB9) := by
  unfold tB9
  rw [ptsOf_append, show 1121 + (sB9).length = 1246 from by decide +kernel]
  exact (good9.of_sub subB9).append gtB10

def tB8 : List ℕ := sB8 ++ tB9

theorem gtB8 : GoodL (ptsOf fB 997 tB8) := by
  unfold tB8
  rw [ptsOf_append, show 997 + (sB8).length = 1121 from by decide +kernel]
  exact (good8.of_sub subB8).append gtB9

def tB7 : List ℕ := sB7 ++ tB8

theorem gtB7 : GoodL (ptsOf fB 873 tB7) := by
  unfold tB7
  rw [ptsOf_append, show 873 + (sB7).length = 997 from by decide +kernel]
  exact (good7.of_sub subB7).append gtB8

def tB6 : List ℕ := sB6 ++ tB7

theorem gtB6 : GoodL (ptsOf fB 748 tB6) := by
  unfold tB6
  rw [ptsOf_append, show 748 + (sB6).length = 873 from by decide +kernel]
  exact (good6.of_sub subB6).append gtB7

def tB5 : List ℕ := sB5 ++ tB6

theorem gtB5 : GoodL (ptsOf fB 624 tB5) := by
  unfold tB5
  rw [ptsOf_append, show 624 + (sB5).length = 748 from by decide +kernel]
  exact (good5.of_sub subB5).append gtB6

def tB4 : List ℕ := sB4 ++ tB5

theorem gtB4 : GoodL (ptsOf fB 500 tB4) := by
  unfold tB4
  rw [ptsOf_append, show 500 + (sB4).length = 624 from by decide +kernel]
  exact (good4.of_sub subB4).append gtB5

def tB3 : List ℕ := sB3 ++ tB4

theorem gtB3 : GoodL (ptsOf fB 376 tB3) := by
  unfold tB3
  rw [ptsOf_append, show 376 + (sB3).length = 500 from by decide +kernel]
  exact (good3.of_sub subB3).append gtB4

def tB2 : List ℕ := sB2 ++ tB3

theorem gtB2 : GoodL (ptsOf fB 251 tB2) := by
  unfold tB2
  rw [ptsOf_append, show 251 + (sB2).length = 376 from by decide +kernel]
  exact (good2.of_sub subB2).append gtB3

def tB1 : List ℕ := sB1 ++ tB2

theorem gtB1 : GoodL (ptsOf fB 127 tB1) := by
  unfold tB1
  rw [ptsOf_append, show 127 + (sB1).length = 251 from by decide +kernel]
  exact (good1.of_sub subB1).append gtB2

def tB0 : List ℕ := sB0 ++ tB1

theorem gtB0 : GoodL (ptsOf fB 0 tB0) := by
  unfold tB0
  rw [ptsOf_append, show 0 + (sB0).length = 127 from by decide +kernel]
  exact (good0.of_sub subB0).append gtB1

/-- `vA[k] = π(k(k+1)/2)` for `k ≤ 16689`. -/
def vA : List ℕ := tA0

/-- `vB[m] = π(m^2)` for `m ≤ 11801`. -/
def vB : List ℕ := tB0

theorem goodA : GoodL (ptsOf fA 0 vA) := gtA0

theorem goodB : GoodL (ptsOf fB 0 vB) := gtB0

/-! ## Reading the tables -/

theorem vA_length : vA.length = 16689 + 1 := by decide +kernel

theorem vB_length : vB.length = 11801 + 1 := by decide +kernel

/-- The list of pairs `(i, v[i])`. -/
def idx (v : List ℕ) : List (ℕ × ℕ) := List.zipWith Prod.mk (List.range v.length) v

theorem mem_idx (v : List ℕ) {i : ℕ} (hi : i < v.length) : (i, v.getD i 0) ∈ idx v := by
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [idx, hi], ?_⟩
  simp [idx, List.getElem_zipWith, List.getElem?_eq_getElem hi]

/-- `π(k(k+1)/2) = vA[k]` for `k ≤ 16689`. -/
theorem piA (k : ℕ) (hk : k ≤ 16689) : Nat.primeCounting (k * (k + 1) / 2) = vA.getD k 0 :=
  goodA _ (mem_ptsOf fA vA (by rw [vA_length]; omega))

/-- `π(m^2) = vB[m]` for `m ≤ 11801`. -/
theorem piB (m : ℕ) (hm : m ≤ 11801) : Nat.primeCounting (m ^ 2) = vB.getD m 0 :=
  goodB _ (mem_ptsOf fB vB (by rw [vB_length]; omega))

/-! ## The pair check: a sorted two-pointer merge -/

/-- Merge the sorted list `as` of `(value, k)` against `bs` of `(m, b)` whose targets `n - b`
are nondecreasing. A hit `value = n - b` is allowed only for `(k, m) = (k0, m0)`.
Recursion is on an explicit fuel argument so both lists stay in constructor form. -/
def walk (n k0 m0 : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | _ + 1, [], _ :: _ => true
  | fuel + 1, (a, k) :: as, (m, b) :: bs =>
    if a < n - b then walk n k0 m0 fuel as ((m, b) :: bs)
    else if a = n - b then (k == k0 && m == m0) && walk n k0 m0 fuel ((a, k) :: as) bs
    else walk n k0 m0 fuel ((a, k) :: as) bs

theorem walk_sound (n k0 m0 : ℕ) (fuel : ℕ) :
    ∀ as bs : List (ℕ × ℕ), as.Pairwise (fun p q => p.1 < q.1) →
      bs.Pairwise (fun p q => n - p.2 ≤ n - q.2) → walk n k0 m0 fuel as bs = true →
      ∀ mb ∈ bs, ∀ ak ∈ as, ak.1 = n - mb.2 → ak.2 = k0 ∧ mb.1 = m0 := by
  induction fuel with
  | zero =>
    intro as bs _ _ hw mb hmb
    cases bs with
    | nil => simp at hmb
    | cons _ _ => simp [walk] at hw
  | succ fuel ih =>
    intro as bs hsa hsb hw mb hmb ak hak heq
    cases bs with
    | nil => simp at hmb
    | cons x bs =>
      obtain ⟨m, b⟩ := x
      cases as with
      | nil => simp at hak
      | cons y as =>
        obtain ⟨a, k⟩ := y
        rw [List.pairwise_cons] at hsa hsb
        simp only [walk] at hw
        -- targets of `bs` are at least `n - b`; values of `as` exceed `a`
        have hmb' : mb = (m, b) ∨ (mb ∈ bs ∧ n - b ≤ n - mb.2) := by
          rcases List.mem_cons.1 hmb with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hsb.1 _ h⟩
        have hak' : ak = (a, k) ∨ (ak ∈ as ∧ a < ak.1) := by
          rcases List.mem_cons.1 hak with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hsa.1 _ h⟩
        split_ifs at hw with h1 h2
        · -- `a < n - b`: drop `(a, k)`
          rcases hak' with rfl | ⟨hak2, -⟩
          · rcases hmb' with rfl | ⟨-, hle⟩
            · simp only at heq
              omega
            · simp only at heq hle
              omega
          · exact ih as ((m, b) :: bs) hsa.2 (List.pairwise_cons.2 hsb) hw mb hmb ak hak2 heq
        · -- `a = n - b`: the hit must be the allowed one
          rw [Bool.and_eq_true] at hw
          obtain ⟨hok, hw⟩ := hw
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rcases hmb' with rfl | ⟨hmb2, -⟩
          · rcases hak' with rfl | ⟨-, hlt⟩
            · exact hok
            · simp only at heq
              omega
          · exact ih ((a, k) :: as) bs (List.pairwise_cons.2 hsa) hsb.2 hw mb hmb2 ak hak heq
        · -- `a > n - b`: drop `(m, b)`
          rcases hmb' with rfl | ⟨hmb2, -⟩
          · rcases hak' with rfl | ⟨-, hlt⟩
            · simp only at heq
              omega
            · simp only at heq
              omega
          · exact ih ((a, k) :: as) bs (List.pairwise_cons.2 hsa) hsb.2 hw mb hmb2 ak hak heq

/-- Sorted `(π(T_k), k)` for `1 ≤ k < 16689`. -/
def asL : List (ℕ × ℕ) := ((idx vA).filter fun p => p.1 != 0 && p.1 < 16689).map fun p => (p.2, p.1)

/-- `(m, π(m^2))` for `1 ≤ m < 11801`, largest `m` first, so targets `7872413 - π(m^2)` increase. -/
def bsL : List (ℕ × ℕ) := ((idx vB).filter fun p => p.1 != 0 && p.1 < 11801).reverse

set_option maxRecDepth 200000 in
theorem asL_chain : asL.IsChain (fun p q => p.1 < q.1) := by decide +kernel

set_option maxRecDepth 200000 in
theorem bsL_chain : bsL.IsChain (fun p q => 7872413 - p.2 ≤ 7872413 - q.2) := by decide +kernel

theorem asL_pairwise : asL.Pairwise (fun p q => p.1 < q.1) := by
  have : Trans (fun p q : ℕ × ℕ => p.1 < q.1) (fun p q : ℕ × ℕ => p.1 < q.1)
      (fun p q : ℕ × ℕ => p.1 < q.1) := ⟨fun h1 h2 => Nat.lt_trans h1 h2⟩
  exact List.isChain_iff_pairwise.1 asL_chain

theorem bsL_pairwise : bsL.Pairwise (fun p q => 7872413 - p.2 ≤ 7872413 - q.2) := by
  have : Trans (fun p q : ℕ × ℕ => 7872413 - p.2 ≤ 7872413 - q.2)
      (fun p q : ℕ × ℕ => 7872413 - p.2 ≤ 7872413 - q.2)
      (fun p q : ℕ × ℕ => 7872413 - p.2 ≤ 7872413 - q.2) := ⟨fun h1 h2 => Nat.le_trans h1 h2⟩
  exact List.isChain_iff_pairwise.1 bsL_chain

theorem walk_eq : walk 7872413 15015 4749 40000 asL bsL = true := by decide +kernel

theorem tri_mono {k k' : ℕ} (h : k ≤ k') : k * (k + 1) / 2 ≤ k' * (k' + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- The only pair for `n = 7872413` is `(15015, 4749)`. -/
theorem pairSet_eq : pairSet 7872413 = {(15015, 4749)} := by
  ext ⟨k, m⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, hm, heq⟩
    simp only at hk hm heq
    have hAK : vA.getD 16689 0 = 7873136 := by decide +kernel
    have hBM : vB.getD 11801 0 = 7872809 := by decide +kernel
    have hk' : k < 16689 := by
      by_contra hbig
      have hmono := Nat.monotone_primeCounting (tri_mono (show 16689 ≤ k by omega))
      rw [piA 16689 le_rfl, hAK] at hmono
      omega
    have hm' : m < 11801 := by
      by_contra hbig
      have hmono := Nat.monotone_primeCounting (Nat.pow_le_pow_left (show 11801 ≤ m by omega) 2)
      rw [piB 11801 le_rfl, hBM] at hmono
      omega
    rw [piA k hk'.le, piB m hm'.le] at heq
    have hA : (vA.getD k 0, k) ∈ asL :=
      List.mem_map.2 ⟨(k, vA.getD k 0), List.mem_filter.2
        ⟨mem_idx vA (by rw [vA_length]; omega), by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega⟩, rfl⟩
    have hB : (m, vB.getD m 0) ∈ bsL :=
      List.mem_reverse.2 (List.mem_filter.2
        ⟨mem_idx vB (by rw [vB_length]; omega), by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega⟩)
    have h := walk_sound 7872413 15015 4749 40000 asL bsL asL_pairwise bsL_pairwise walk_eq
      _ hB _ hA (by simp only; omega)
    exact h
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [piA _ (by norm_num), piB _ (by norm_num)]
    decide +kernel

/-! ## Main results -/

/-- `a(7872413) = 1`, witnessed only by `7872413 = π(15015·(15015+1)/2) + π(4749^2)`. -/
theorem a_eq_one : a 7872413 = 1 := by
  rw [a, pairSet_eq, Set.ncard_singleton]

/-- The conjecture as printed on OEIS A262999 is false. -/
theorem not_conjecture : ¬ Conjecture := fun h => absurd (h.2 _ a_eq_one) (by decide)

/-- The conjecture stays false after adding the omitted `590` to the list. -/
theorem not_conjectureWith590 : ¬ ConjectureWith590 := fun h => absurd (h.2 _ a_eq_one) (by decide)

end A262999
