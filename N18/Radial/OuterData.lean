import N18.Radial.OfferSum

namespace N18.Interpolation.LabelLaw.Ball.Offers

private def n0 : Node := ⟨0,0,51/1000⟩
private def n1 : Node := ⟨0,51/1000,19/200⟩
private def n2 : Node := ⟨51/1000,19/200,31/200⟩
private def n3 : Node := ⟨19/200,31/200,23/100⟩
private def n4 : Node := ⟨31/200,23/100,7/20⟩
private def n5 : Node := ⟨23/100,7/20,11/20⟩
private def n6 : Node := ⟨7/20,11/20,81/100⟩
private def n7 : Node := ⟨11/20,81/100,1⟩
private def n8 : Node := ⟨81/100,1,1⟩
private def s0 : Node := ⟨0,0,1/6⟩
private def s1 : Node := ⟨0,1/6,1/3⟩
private def s2 : Node := ⟨1/6,1/3,1/2⟩
private def s3 : Node := ⟨1/3,1/2,2/3⟩
private def s4 : Node := ⟨1/2,2/3,5/6⟩
private def s5 : Node := ⟨2/3,5/6,1⟩
private def s6 : Node := ⟨5/6,1,1⟩
private def b0 : Node := ⟨0,0,1/2⟩
private def b1 : Node := ⟨0,1/2,1⟩
private def b2 : Node := ⟨1/2,1,1⟩

set_option maxRecDepth 8192

-- models/radius070b.json (5b7ec1a9fc696ddd8e0b97fe4cc072e42fd6dc78859edcd095c4bfeb6f42c118)
def outerPairs : List Patch :=
  let entry := patch 2000000000017471223
  [
    entry n0 n0 true true 0 0 0,
    entry n1 n0 true true 0 0 0,
    entry n2 n0 true true 0 0 3944487898310000000,
    entry n3 n0 true true 0 0 3979922092884000000,
    entry n4 n0 true true 0 0 0,
    entry n5 n0 true true 0 0 1518594017130000000,
    entry n6 n0 true true 800000000000000000 356460844980000000 800000000000000000,
    entry n7 n0 true true 67254419888000000 0 1366515420652000000,
    entry n8 n0 true true 1169143360916000000 1930500243400000000 742489578070000000,
    entry n1 n1 true true 288199462000000 288199462000000 107540143968000000,
    entry n2 n1 true true 1073684226000000 1073684226000000 0,
    entry n3 n1 true true 1073684226000000 1073684226000000 0,
    entry n4 n1 true true 1073684226000000 1073684226000000 0,
    entry n5 n1 true true 1073684226000000 1073684226000000 748077188884000000,
    entry n6 n1 true true 279219026090000000 801073684226000000 800000000000000000,
    entry n7 n1 true true 1073684226000000 1073684226000000 0,
    entry n8 n1 true true 1073684226000000 6345071217916000000 0,
    entry n1 s0 true false 0 0 2708743368128000000,
    entry n1 s1 true false 0 0 926806240150000000,
    entry n1 s2 true false 0 0 519234452298000000,
    entry n1 s3 true false 0 0 377308525340000000,
    entry n1 s4 true false 0 519351151736000000 0,
    entry n1 s5 true false 0 339017027346000000 0,
    entry n1 s6 true false 0 249723169626000000 0,
    entry n1 b0 false true 0 18271873064000000 0,
    entry n1 b1 false true 0 0 0,
    entry n1 b2 false true 0 0 0,
    entry n1 b0 false false 0 0 0,
    entry n1 b1 false false 0 0 0,
    entry n1 b2 false false 0 0 0,
    entry n2 n2 true true 1000000016000000 1000000016000000 0,
    entry n3 n2 true true 2000000016000000 2000000016000000 0,
    entry n4 n2 true true 2000000016000000 2000000016000000 0,
    entry n5 n2 true true 2000000016000000 2000000016000000 0,
    entry n6 n2 true true 780281656820000000 646065362312000000 800000000000000000,
    entry n7 n2 true true 2000000016000000 1134606149472000000 517623490760000000,
    entry n8 n2 true true 2000000016000000 2000000016000000 0,
    entry n2 s0 true false 0 0 0,
    entry n2 s1 true false 0 0 1774490737964000000,
    entry n2 s2 true false 0 0 957106833964000000,
    entry n2 s3 true false 0 899660045846000000 191779110134000000,
    entry n2 s4 true false 0 790804991672000000 0,
    entry n2 s5 true false 0 504072128834000000 0,
    entry n2 s6 true false 0 383208387138000000 0,
    entry n2 b0 false true 0 0 0,
    entry n2 b1 false true 0 0 0,
    entry n2 b2 false true 0 0 0,
    entry n2 b0 false false 0 0 0,
    entry n2 b1 false false 0 0 0,
    entry n2 b2 false false 0 0 0,
    entry n3 n3 true true 1000000016000000 1000000016000000 0,
    entry n4 n3 true true 2000000016000000 2000000016000000 0,
    entry n5 n3 true true 2000000016000000 2000000016000000 0,
    entry n6 n3 true true 322000000016000000 313030861634000000 288804786238000000,
    entry n7 n3 true true 2000000016000000 6446128402000000 0,
    entry n8 n3 true true 2000000016000000 2000000016000000 0,
    entry n3 s0 true false 0 0 1839014229246000000,
    entry n3 s1 true false 0 0 2162659699394000000,
    entry n3 s2 true false 0 1784044476312000000 846870283724000000,
    entry n3 s3 true false 0 1735816490800000000 0,
    entry n3 s4 true false 0 993101359916000000 0,
    entry n3 s5 true false 0 689581601884000000 0,
    entry n3 s6 true false 0 475706940946000000 0,
    entry n3 b0 false true 0 0 0,
    entry n3 b1 false true 0 0 0,
    entry n3 b2 false true 0 0 0,
    entry n3 b0 false false 0 0 0,
    entry n3 b1 false false 0 686196606000000 0,
    entry n3 b2 false false 296552178000000 0 0,
    entry n4 n4 true true 1000000016000000 1000000016000000 0,
    entry n5 n4 true true 2000000016000000 2000000016000000 0,
    entry n6 n4 true true 2000000016000000 2000000016000000 0,
    entry n7 n4 true true 2000000016000000 2000000016000000 0,
    entry n8 n4 true true 2000000016000000 2000000016000000 0,
    entry n4 s0 true false 0 0 0,
    entry n4 s1 true false 0 0 2465318289564000000,
    entry n4 s2 true false 0 0 2590457183848000000,
    entry n4 s3 true false 0 1291700523430000000 1067487923112000000,
    entry n4 s4 true false 0 2324003867390000000 0,
    entry n4 s5 true false 0 1341986942524000000 0,
    entry n4 s6 true false 0 876892443574000000 0,
    entry n4 b0 false true 0 13658487532000000 0,
    entry n4 b1 false true 0 0 0,
    entry n4 b2 false true 0 0 0,
    entry n4 b0 false false 0 0 0,
    entry n4 b1 false false 0 0 0,
    entry n4 b2 false false 0 0 0,
    entry n5 n5 true true 1000000016000000 1000000016000000 0,
    entry n6 n5 true true 2000000016000000 2000000016000000 0,
    entry n7 n5 true true 2000000016000000 2000000016000000 0,
    entry n8 n5 true true 2000000016000000 2000000016000000 0,
    entry n5 s0 true false 0 0 4127175464100000000,
    entry n5 s1 true false 0 0 0,
    entry n5 s2 true false 0 0 1371517344508000000,
    entry n5 s3 true false 0 0 2138023816834000000,
    entry n5 s4 true false 0 4673835019020000000 46524009940000000,
    entry n5 s5 true false 0 2174715277882000000 0,
    entry n5 s6 true false 0 1020358366344000000 0,
    entry n5 b0 false true 0 0 0,
    entry n5 b1 false true 0 0 0,
    entry n5 b2 false true 0 0 0,
    entry n5 b0 false false 0 0 0,
    entry n5 b1 false false 0 0 0,
    entry n5 b2 false false 0 0 0,
    entry n6 n6 true true 1000000016000000 1000000016000000 0,
    entry n7 n6 true true 2000000016000000 2000000016000000 0,
    entry n8 n6 true true 2000000016000000 2000000016000000 0,
    entry n6 s0 true false 0 278014928868000000 1843535612490000000,
    entry n6 s1 true false 0 0 604279558100000000,
    entry n6 s2 true false 0 0 800000000000000000,
    entry n6 s3 true false 0 1294894290478000000 263179616512000000,
    entry n6 s4 true false 0 428396041912000000 1887039463234000000,
    entry n6 s5 true false 0 3839643307732000000 320000000000000000,
    entry n6 s6 true false 293818150404000000 340686472040000000 320000000000000000,
    entry n6 b0 false true 0 0 0,
    entry n6 b1 false true 145865527896000000 0 0,
    entry n6 b2 false true 0 0 0,
    entry n6 b0 false false 0 0 0,
    entry n6 b1 false false 0 0 100392468522000000,
    entry n6 b2 false false 0 81651072474000000 0,
    entry n7 n7 true true 1000000016000000 1000000016000000 0,
    entry n8 n7 true true 2000000016000000 2000000016000000 0,
    entry n7 s0 true false 320000000000000000 320000000000000000 1122015162590000000,
    entry n7 s1 true false 0 1121324325646000000 2488014807178000000,
    entry n7 s2 true false 0 0 2920691643578000000,
    entry n7 s3 true false 0 969657424394000000 1207991831672000000,
    entry n7 s4 true false 0 0 480000000000000000,
    entry n7 s5 true false 225209698584000000 50167976212000000 480000000000000000,
    entry n7 s6 true false 467581225686000000 4239362269450000000 480000000000000000,
    entry n7 b0 false true 0 0 0,
    entry n7 b1 false true 0 0 0,
    entry n7 b2 false true 0 0 0,
    entry n7 b0 false false 0 0 0,
    entry n7 b1 false false 0 0 0,
    entry n7 b2 false false 0 0 0,
    entry n8 n8 true true 1000000016000000 1000000016000000 0,
    entry n8 s0 true false 0 91960748298000000 505750917788000000,
    entry n8 s1 true false 0 146937665204000000 3593386339288000000,
    entry n8 s2 true false 0 1713553373870000000 797066502436000000,
    entry n8 s3 true false 640000000000000000 480000000000000000 640000000000000000,
    entry n8 s4 true false 0 0 0,
    entry n8 s5 true false 0 364597079396000000 0,
    entry n8 s6 true false 0 0 0,
    entry n8 b0 false true 160000000000000000 0 115611712180000000,
    entry n8 b1 false true 0 0 0,
    entry n8 b2 false true 0 320000000000000000 79492414982000000,
    entry n8 b0 false false 0 0 298671550654000000,
    entry n8 b1 false false 0 0 0,
    entry n8 b2 false false 0 0 0
  ]

theorem outer_check : check outerPairs = true := by native_decide

end N18.Interpolation.LabelLaw.Ball.Offers
