import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part4 : List Erdos1011Row := [⟨[(716, (1 : Int)), (35, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (59, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part4_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part4 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1311, 1312, 1313, 1363, 1377, 1378, 1380, 1381, 1391, 1392, 1409, 1410] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part4, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part5 : List Erdos1011Row := [⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part5_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part5 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1514, 1608, 1658, 1659, 1746, 1763, 1765, 1778, 1779, 1797, 1901, 1995] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part5, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part6 : List Erdos1011Row := [⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(998, (1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part6_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part6 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2046, 2133, 2154, 2155, 2156, 2157, 2158, 2159, 2180, 2181, 2182, 2204] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part6, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part7 : List Erdos1011Row := [⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part7_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part7 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2209, 2210, 2211, 2222, 2282, 2369, 2424, 2511, 2537, 2568, 2569, 2586] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part7, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part4_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part5_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part6_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse31_part7_sub
end ProofLab.Erdos1011N41
