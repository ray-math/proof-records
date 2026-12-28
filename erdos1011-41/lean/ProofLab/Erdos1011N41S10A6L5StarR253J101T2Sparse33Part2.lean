import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part8 : List Erdos1011Row := [⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1179, 1180, 1190, 1192, 1200, 1228, 1229, 1232, 1247, 1248, 1254, 1292] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part9 : List Erdos1011Row := [⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1295, 1298, 1306, 1309, 1317, 1320, 1329, 1388, 1398, 1432, 1443, 1468] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part10 : List Erdos1011Row := [⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1480, 1503, 1514, 1523, 1537, 1562, 1574, 1597, 1608, 1617, 1635, 1673] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part11 : List Erdos1011Row := [⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1692, 1697, 1726, 1742, 1755, 1785, 1789, 1790, 1800, 1802, 1803, 1804] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part9_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part10_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse33_part11_sub
end ProofLab.Erdos1011N41
