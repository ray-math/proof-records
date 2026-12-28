import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part4 : List Erdos1011Row := [⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part4_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part4 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [797, 867, 879, 889, 961, 973, 984, 1032, 1033, 1091, 1107, 1123] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part4, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part5 : List Erdos1011Row := [⟨[(49, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part5_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part5 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1160, 1187, 1189, 1190, 1191, 1202, 1209, 1216, 1230, 1239, 1257, 1266] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part5, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part6 : List Erdos1011Row := [⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(741, (1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part6_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part6 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1273, 1343, 1354, 1365, 1371, 1372, 1373, 1376, 1377, 1378, 1391, 1392] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part6, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part7 : List Erdos1011Row := [⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part7_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part7 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1410, 1424, 1494, 1505, 1516, 1588, 1599, 1610, 1658, 1662, 1717, 1733] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part7, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part4_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part5_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part6_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part7_sub
end ProofLab.Erdos1011N41
