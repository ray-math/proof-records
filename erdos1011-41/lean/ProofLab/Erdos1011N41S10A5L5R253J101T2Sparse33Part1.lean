import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part4 : List Erdos1011Row := [⟨[(67, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [994, 1028, 1090, 1094, 1095, 1121, 1135, 1146, 1178, 1192, 1203, 1225] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part5 : List Erdos1011Row := [⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part5_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1232, 1238, 1244, 1249, 1272, 1290, 1315, 1316, 1317, 1331, 1332, 1333] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part6 : List Erdos1011Row := [⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part6_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1361, 1381, 1428, 1435, 1446, 1452, 1472, 1522, 1529, 1540, 1546, 1578] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part7 : List Erdos1011Row := [⟨[(67, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(876, (1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part7_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1613, 1624, 1625, 1634, 1637, 1638, 1645, 1651, 1652, 1656, 1657, 1660] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part4_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part5_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part6_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse33_part7_sub
end ProofLab.Erdos1011N41
