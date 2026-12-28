import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part8 : List Erdos1011Row := [⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part8_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1541, 1581, 1623, 1624, 1625, 1633, 1635, 1638, 1644, 1652, 1653, 1656] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part9 : List Erdos1011Row := [⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(900, (1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part9_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1657, 1662, 1669, 1673, 1674, 1675, 1680, 1685, 1688, 1694, 1702, 1713] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part10 : List Erdos1011Row := [⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part10_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1720, 1729, 1735, 1742, 1747, 1753, 1760, 1774, 1783, 1790, 1796, 1808] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part11 : List Erdos1011Row := [⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part11_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1814, 1830, 1837, 1848, 1854, 1866, 1872, 1888, 1899, 1910, 1921, 1924] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part8_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part9_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part10_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse46_part11_sub
end ProofLab.Erdos1011N41
