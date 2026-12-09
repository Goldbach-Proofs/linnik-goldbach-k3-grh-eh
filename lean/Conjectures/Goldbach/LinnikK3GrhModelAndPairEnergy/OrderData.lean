import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderData0
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderData1

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS

section

namespace Goldbach.Linnik

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
def checkedOrderBlocks : List (List (ℕ × ℕ)) :=
  [data0, data1, data2, data3, data4, data5, data6, data7, data8, data9, data10, data11,
   data12, data13, data14, data15, data16, data17, data18, data19, data20, data21, data22, data23,
   data24, data25, data26, data27, data28, data29, data30, data31, data32, data33, data34, data35,
   data36, data37, data38, data39, data40, data41, data42, data43, data44, data45, data46, data47,
   data48, data49, data50, data51, data52, data53, data54, data55, data56, data57, data58, data59,
   data60, data61, data62, data63, data64, data65, data66, data67, data68, data69, data70, data71,
   data72, data73, data74, data75, data76, data77, data78, data79, data80, data81, data82, data83,
   data84, data85, data86, data87, data88, data89, data90, data91, data92, data93, data94, data95,
   data96, data97, data98, data99, data100, data101, data102, data103, data104, data105, data106, data107,
   data108, data109, data110, data111, data112, data113, data114, data115, data116, data117, data118, data119,
   data120, data121, data122, data123, data124, data125, data126, data127]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem checkedOrderBlocks_eq :
    checkedOrderBlocks = (List.range 128).map (fun j => orderEntries (512 * j) 512) := by
  change [data0, data1, data2, data3, data4, data5, data6, data7, data8, data9, data10, data11,
   data12, data13, data14, data15, data16, data17, data18, data19, data20, data21, data22, data23,
   data24, data25, data26, data27, data28, data29, data30, data31, data32, data33, data34, data35,
   data36, data37, data38, data39, data40, data41, data42, data43, data44, data45, data46, data47,
   data48, data49, data50, data51, data52, data53, data54, data55, data56, data57, data58, data59,
   data60, data61, data62, data63, data64, data65, data66, data67, data68, data69, data70, data71,
   data72, data73, data74, data75, data76, data77, data78, data79, data80, data81, data82, data83,
   data84, data85, data86, data87, data88, data89, data90, data91, data92, data93, data94, data95,
   data96, data97, data98, data99, data100, data101, data102, data103, data104, data105, data106, data107,
   data108, data109, data110, data111, data112, data113, data114, data115, data116, data117, data118, data119,
   data120, data121, data122, data123, data124, data125, data126, data127] =
    [orderEntries 0 512, orderEntries 512 512, orderEntries 1024 512, orderEntries 1536 512, orderEntries 2048 512, orderEntries 2560 512,
     orderEntries 3072 512, orderEntries 3584 512, orderEntries 4096 512, orderEntries 4608 512, orderEntries 5120 512, orderEntries 5632 512,
     orderEntries 6144 512, orderEntries 6656 512, orderEntries 7168 512, orderEntries 7680 512, orderEntries 8192 512, orderEntries 8704 512,
     orderEntries 9216 512, orderEntries 9728 512, orderEntries 10240 512, orderEntries 10752 512, orderEntries 11264 512, orderEntries 11776 512,
     orderEntries 12288 512, orderEntries 12800 512, orderEntries 13312 512, orderEntries 13824 512, orderEntries 14336 512, orderEntries 14848 512,
     orderEntries 15360 512, orderEntries 15872 512, orderEntries 16384 512, orderEntries 16896 512, orderEntries 17408 512, orderEntries 17920 512,
     orderEntries 18432 512, orderEntries 18944 512, orderEntries 19456 512, orderEntries 19968 512, orderEntries 20480 512, orderEntries 20992 512,
     orderEntries 21504 512, orderEntries 22016 512, orderEntries 22528 512, orderEntries 23040 512, orderEntries 23552 512, orderEntries 24064 512,
     orderEntries 24576 512, orderEntries 25088 512, orderEntries 25600 512, orderEntries 26112 512, orderEntries 26624 512, orderEntries 27136 512,
     orderEntries 27648 512, orderEntries 28160 512, orderEntries 28672 512, orderEntries 29184 512, orderEntries 29696 512, orderEntries 30208 512,
     orderEntries 30720 512, orderEntries 31232 512, orderEntries 31744 512, orderEntries 32256 512, orderEntries 32768 512, orderEntries 33280 512,
     orderEntries 33792 512, orderEntries 34304 512, orderEntries 34816 512, orderEntries 35328 512, orderEntries 35840 512, orderEntries 36352 512,
     orderEntries 36864 512, orderEntries 37376 512, orderEntries 37888 512, orderEntries 38400 512, orderEntries 38912 512, orderEntries 39424 512,
     orderEntries 39936 512, orderEntries 40448 512, orderEntries 40960 512, orderEntries 41472 512, orderEntries 41984 512, orderEntries 42496 512,
     orderEntries 43008 512, orderEntries 43520 512, orderEntries 44032 512, orderEntries 44544 512, orderEntries 45056 512, orderEntries 45568 512,
     orderEntries 46080 512, orderEntries 46592 512, orderEntries 47104 512, orderEntries 47616 512, orderEntries 48128 512, orderEntries 48640 512,
     orderEntries 49152 512, orderEntries 49664 512, orderEntries 50176 512, orderEntries 50688 512, orderEntries 51200 512, orderEntries 51712 512,
     orderEntries 52224 512, orderEntries 52736 512, orderEntries 53248 512, orderEntries 53760 512, orderEntries 54272 512, orderEntries 54784 512,
     orderEntries 55296 512, orderEntries 55808 512, orderEntries 56320 512, orderEntries 56832 512, orderEntries 57344 512, orderEntries 57856 512,
     orderEntries 58368 512, orderEntries 58880 512, orderEntries 59392 512, orderEntries 59904 512, orderEntries 60416 512, orderEntries 60928 512,
     orderEntries 61440 512, orderEntries 61952 512, orderEntries 62464 512, orderEntries 62976 512, orderEntries 63488 512, orderEntries 64000 512,
     orderEntries 64512 512, orderEntries 65024 512]
  simp only [data0_eq, data1_eq, data2_eq, data3_eq, data4_eq, data5_eq, data6_eq, data7_eq, data8_eq, data9_eq,
    data10_eq, data11_eq, data12_eq, data13_eq, data14_eq, data15_eq, data16_eq, data17_eq, data18_eq, data19_eq,
    data20_eq, data21_eq, data22_eq, data23_eq, data24_eq, data25_eq, data26_eq, data27_eq, data28_eq, data29_eq,
    data30_eq, data31_eq, data32_eq, data33_eq, data34_eq, data35_eq, data36_eq, data37_eq, data38_eq, data39_eq,
    data40_eq, data41_eq, data42_eq, data43_eq, data44_eq, data45_eq, data46_eq, data47_eq, data48_eq, data49_eq,
    data50_eq, data51_eq, data52_eq, data53_eq, data54_eq, data55_eq, data56_eq, data57_eq, data58_eq, data59_eq,
    data60_eq, data61_eq, data62_eq, data63_eq, data64_eq, data65_eq, data66_eq, data67_eq, data68_eq, data69_eq,
    data70_eq, data71_eq, data72_eq, data73_eq, data74_eq, data75_eq, data76_eq, data77_eq, data78_eq, data79_eq,
    data80_eq, data81_eq, data82_eq, data83_eq, data84_eq, data85_eq, data86_eq, data87_eq, data88_eq, data89_eq,
    data90_eq, data91_eq, data92_eq, data93_eq, data94_eq, data95_eq, data96_eq, data97_eq, data98_eq, data99_eq,
    data100_eq, data101_eq, data102_eq, data103_eq, data104_eq, data105_eq, data106_eq, data107_eq, data108_eq, data109_eq,
    data110_eq, data111_eq, data112_eq, data113_eq, data114_eq, data115_eq, data116_eq, data117_eq, data118_eq, data119_eq,
    data120_eq, data121_eq, data122_eq, data123_eq, data124_eq, data125_eq, data126_eq, data127_eq]

end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

set_option maxHeartbeats 4000000 in
def checkedOrderMoments : List (ℕ × ℕ) :=
  [(493047214917, 63747561306867), (495429709646, 190651882733797), (495734201452, 317686985229779),
   (495676089842, 444555461953430), (495744108983, 571541063799169), (495601513989, 698244394039814),
   (495406192672, 824738470121199), (495845566628, 952381512339233), (496452030166, 1080747334899091),
   (495524565239, 1205640713260455), (495341248654, 1331924426602481), (496154823513, 1461133481446122),
   (495148424644, 1584898944226432), (495712380545, 1713525965386548), (496806400952, 1844622874477616),
   (494894116451, 1964230701941221), (495553471049, 2093575686458107), (496379578082, 2224197110939538),
   (495615942834, 2347703159142563), (495660819140, 2474777576117982), (496043950342, 2603701407186131),
   (495557739931, 2728018088883807), (495556549983, 2854827989147517), (496244143095, 2985855281086955),
   (495561795535, 3108648472748965), (495024666182, 3231888327848932), (496943451900, 3371685662213948),
   (495095472638, 3485957002341744), (495794971382, 3617720375175168), (496553782543, 3750477570018108),
   (494886256018, 3864563551095663), (496007870880, 4000203632114945), (496032225175, 4127464361225104),
   (495361254603, 4248666262640178), (495776212583, 4379091446546043), (496314244158, 4510977381286198),
   (495339588125, 4628920537338945), (495680689594, 4758954408877067), (496225762915, 4891258513360761),
   (495349571865, 5009438232616391), (495319488926, 5135827726953997), (496649974208, 5276809638737837),
   (495150047221, 5387669466289826), (495794367657, 5521522050586993), (496937787582, 5661633870543000),
   (494960253144, 5765847582710767), (495492778269, 5898752751943974), (496157999962, 6033707325458375),
   (495810099445, 6156455421568560), (495660895852, 6281473991975979), (495913289866, 6411636299077073),
   (495330949206, 6530875549050960), (495466736625, 6659404624923019), (496730725243, 6803645269975470),
   (495748487406, 6917215849675102), (495082118369, 7034558270870618), (496494502836, 7181743078803479),
   (495041999297, 7287456733911505), (495738892723, 7424532584112576), (496767698398, 7567222324832806),
   (494844412946, 7664624584874819), (495664532568, 7804076892620608), (496958784326, 7951808148002428),
   (495611161250, 8057265846086954)]

end Goldbach.Linnik

end

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS
