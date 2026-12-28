import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part8 : List Erdos1011Row := [⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part8_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1177, 1182, 1186, 1196, 1207, 1222, 1225, 1227, 1232, 1236, 1247, 1257] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part9 : List Erdos1011Row := [⟨[(9, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part9_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1262, 1279, 1297, 1316, 1328, 1331, 1333, 1337, 1349, 1373, 1398, 1403] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part10 : List Erdos1011Row := [⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part10_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1413, 1425, 1476, 1481, 1492, 1501, 1507, 1523, 1530, 1541, 1547, 1559] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part11 : List Erdos1011Row := [⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part11_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1565, 1581, 1587, 1603, 1614, 1623, 1624, 1625, 1635, 1639, 1640, 1644] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part8_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part9_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part10_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse49_part11_sub
end ProofLab.Erdos1011N41
