import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part4 : List Erdos1011Row := [⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [976, 1076, 1081, 1082, 1086, 1090, 1091, 1095, 1096, 1124, 1131, 1138] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part5 : List Erdos1011Row := [⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part5_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1181, 1188, 1195, 1249, 1250, 1254, 1265, 1276, 1310, 1316, 1318, 1330] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part6 : List Erdos1011Row := [⟨[(39, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part6_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1339, 1381, 1405, 1416, 1427, 1440, 1472, 1499, 1510, 1521, 1540, 1573] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part7 : List Erdos1011Row := [⟨[(67, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part7_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1580, 1598, 1623, 1624, 1625, 1639, 1646, 1653, 1657, 1660, 1661, 1663] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part4_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part5_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part6_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse8_part7_sub
end ProofLab.Erdos1011N41
