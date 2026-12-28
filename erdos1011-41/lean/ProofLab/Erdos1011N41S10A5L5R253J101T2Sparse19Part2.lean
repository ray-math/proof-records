import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part8 : List Erdos1011Row := [⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part8_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1231, 1232, 1236, 1247, 1250, 1279, 1296, 1297, 1317, 1318, 1357, 1362] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part9 : List Erdos1011Row := [⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part9_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1378, 1425, 1434, 1445, 1453, 1476, 1523, 1530, 1539, 1541, 1552, 1581] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part10 : List Erdos1011Row := [⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part10_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1614, 1619, 1620, 1635, 1639, 1640, 1649, 1650, 1651, 1652, 1654, 1657] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part11 : List Erdos1011Row := [⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part11_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1664, 1669, 1681, 1682, 1685, 1689, 1694, 1705, 1725, 1732, 1741, 1752] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part8_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part9_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part10_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse19_part11_sub
end ProofLab.Erdos1011N41
