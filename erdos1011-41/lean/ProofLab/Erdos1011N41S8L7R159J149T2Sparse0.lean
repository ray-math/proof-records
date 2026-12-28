import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 3/639 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l7_R159J149t2_sparse0 : List Erdos1011Row :=
  [⟨[(1156, (1 : Int)), (1157, (1 : Int)), (1158, (1 : Int)), (1160, (1 : Int)), (1161, (1 : Int)), (1164, (1 : Int)), (1165, (1 : Int)), (1166, (1 : Int)), (1188, (1 : Int)), (1190, (1 : Int)), (1192, (1 : Int)), (1196, (1 : Int)), (1198, (1 : Int)), (1204, (1 : Int)), (1206, (1 : Int)), (1208, (1 : Int)), (1284, (1 : Int)), (1285, (1 : Int)), (1286, (1 : Int)), (1288, (1 : Int)), (1289, (1 : Int)), (1292, (1 : Int)), (1293, (1 : Int)), (1294, (1 : Int)), (1316, (1 : Int)), (1318, (1 : Int)), (1320, (1 : Int)), (1324, (1 : Int)), (1326, (1 : Int)), (1332, (1 : Int)), (1334, (1 : Int)), (1336, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1156, (-1 : Int)), (1157, (-1 : Int)), (1158, (-1 : Int)), (1160, (-1 : Int)), (1161, (-1 : Int)), (1164, (-1 : Int)), (1165, (-1 : Int)), (1166, (-1 : Int)), (1284, (-1 : Int)), (1285, (-1 : Int)), (1286, (-1 : Int)), (1288, (-1 : Int)), (1289, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1188, (-1 : Int)), (1190, (-1 : Int)), (1192, (-1 : Int)), (1196, (-1 : Int)), (1198, (-1 : Int)), (1204, (-1 : Int)), (1206, (-1 : Int)), (1208, (-1 : Int)), (1316, (-1 : Int)), (1318, (-1 : Int)), (1320, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1332, (-1 : Int)), (1334, (-1 : Int)), (1336, (-1 : Int))], none, some (-1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l7_R159J149t2_sparse0_eq : erdos1011LP_n41_s8l7_R159J149t2_sparse0 = erdos1011LPSelectRows (erdos1011LPRows 8 7 4 39 13 0 159 149 2) [541, 574, 575] := by
  decide +kernel

end ProofLab.Erdos1011N41
