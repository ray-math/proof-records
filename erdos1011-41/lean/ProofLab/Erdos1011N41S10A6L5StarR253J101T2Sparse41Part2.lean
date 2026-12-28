import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part8 : List Erdos1011Row := [⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(622, (1 : Int)), (13, (-1 : Int)), (19, (-1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1017, 1030, 1042, 1062, 1069, 1084, 1100, 1116, 1132, 1154, 1157, 1159] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part9 : List Erdos1011Row := [⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1164, 1165, 1169, 1170, 1172, 1175, 1176, 1188, 1192, 1197, 1228, 1229] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part10 : List Erdos1011Row := [⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1235, 1248, 1252, 1254, 1262, 1273, 1295, 1298, 1309, 1314, 1320, 1327] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part11 : List Erdos1011Row := [⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1329, 1342, 1360, 1382, 1387, 1388, 1390, 1397, 1405, 1406, 1431, 1442] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse41_part11_sub
end ProofLab.Erdos1011N41
