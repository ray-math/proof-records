import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part4 : List Erdos1011Row := [⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [690, 692, 698, 701, 704, 770, 772, 894, 1071, 1076, 1089, 1094] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part5 : List Erdos1011Row := [⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part5_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1096, 1107, 1108, 1110, 1118, 1122, 1123, 1175, 1222, 1227, 1228, 1239] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part6 : List Erdos1011Row := [⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part6_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1244, 1316, 1317, 1318, 1331, 1349, 1351, 1367, 1368, 1440, 1534, 1540] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part7 : List Erdos1011Row := [⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part7_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1623, 1624, 1625, 1633, 1638, 1640, 1650, 1651, 1652, 1653, 1656, 1657] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part4_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part5_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part6_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse56_part7_sub
end ProofLab.Erdos1011N41
