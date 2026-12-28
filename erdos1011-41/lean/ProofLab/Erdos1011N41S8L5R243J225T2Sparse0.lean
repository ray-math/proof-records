import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 3/989 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l5_R243J225t2_sparse0 : List Erdos1011Row :=
  [⟨[(1128, (1 : Int)), (1129, (1 : Int)), (1132, (1 : Int)), (1133, (1 : Int)), (1134, (1 : Int)), (1144, (1 : Int)), (1160, (1 : Int)), (1161, (1 : Int)), (1164, (1 : Int)), (1165, (1 : Int)), (1166, (1 : Int)), (1176, (1 : Int)), (1192, (1 : Int)), (1193, (1 : Int)), (1196, (1 : Int)), (1197, (1 : Int)), (1198, (1 : Int)), (1208, (1 : Int)), (1224, (1 : Int)), (1225, (1 : Int)), (1228, (1 : Int)), (1229, (1 : Int)), (1230, (1 : Int)), (1240, (1 : Int)), (1256, (1 : Int)), (1257, (1 : Int)), (1260, (1 : Int)), (1261, (1 : Int)), (1262, (1 : Int)), (1272, (1 : Int)), (1288, (1 : Int)), (1289, (1 : Int)), (1292, (1 : Int)), (1293, (1 : Int)), (1294, (1 : Int)), (1304, (1 : Int)), (1320, (1 : Int)), (1321, (1 : Int)), (1324, (1 : Int)), (1325, (1 : Int)), (1326, (1 : Int)), (1336, (1 : Int)), (1352, (1 : Int)), (1353, (1 : Int)), (1356, (1 : Int)), (1357, (1 : Int)), (1358, (1 : Int)), (1368, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1128, (-1 : Int)), (1129, (-1 : Int)), (1144, (-1 : Int)), (1160, (-1 : Int)), (1161, (-1 : Int)), (1176, (-1 : Int)), (1192, (-1 : Int)), (1193, (-1 : Int)), (1208, (-1 : Int)), (1224, (-1 : Int)), (1225, (-1 : Int)), (1240, (-1 : Int)), (1256, (-1 : Int)), (1257, (-1 : Int)), (1272, (-1 : Int)), (1288, (-1 : Int)), (1289, (-1 : Int)), (1304, (-1 : Int)), (1320, (-1 : Int)), (1321, (-1 : Int)), (1336, (-1 : Int)), (1352, (-1 : Int)), (1353, (-1 : Int)), (1368, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1132, (-1 : Int)), (1133, (-1 : Int)), (1134, (-1 : Int)), (1164, (-1 : Int)), (1165, (-1 : Int)), (1166, (-1 : Int)), (1196, (-1 : Int)), (1197, (-1 : Int)), (1198, (-1 : Int)), (1228, (-1 : Int)), (1229, (-1 : Int)), (1230, (-1 : Int)), (1260, (-1 : Int)), (1261, (-1 : Int)), (1262, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1325, (-1 : Int)), (1326, (-1 : Int)), (1356, (-1 : Int)), (1357, (-1 : Int)), (1358, (-1 : Int))], none, some (-1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l5_R243J225t2_sparse0_eq : erdos1011LP_n41_s8l5_R243J225t2_sparse0 = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 243 225 2) [803, 852, 853] := by
  decide +kernel

end ProofLab.Erdos1011N41
