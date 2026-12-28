import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part4 : List Erdos1011Row := [⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part4_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [760, 762, 793, 800, 805, 879, 890, 901, 973, 983, 995, 1103] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part5 : List Erdos1011Row := [⟨[(57, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part5_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1119, 1135, 1159, 1160, 1161, 1166, 1175, 1176, 1183, 1192, 1219, 1229] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part6 : List Erdos1011Row := [⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(741, (1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part6_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1249, 1276, 1364, 1380, 1381, 1382, 1384, 1386, 1387, 1388, 1420, 1427] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part7 : List Erdos1011Row := [⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(804, (1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part7_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1434, 1436, 1504, 1515, 1526, 1530, 1598, 1609, 1620, 1727, 1743, 1759] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse4_part7_sub
end ProofLab.Erdos1011N41
