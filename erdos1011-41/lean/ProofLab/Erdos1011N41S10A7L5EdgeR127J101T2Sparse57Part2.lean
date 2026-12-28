import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part8 : List Erdos1011Row := [⟨[(49, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part8_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part8 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1749, 1764, 1765, 1778, 1779, 1797, 1811, 1881, 1892, 1903, 1975, 1986] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part8, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part9 : List Erdos1011Row := [⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part9_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part9 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1997, 2045, 2049, 2104, 2120, 2136, 2156, 2158, 2159, 2160, 2182, 2204] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part9, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part10 : List Erdos1011Row := [⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part10_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part10 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2210, 2211, 2222, 2233, 2280, 2284, 2340, 2356, 2372, 2422, 2423, 2482] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part10, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part11 : List Erdos1011Row := [⟨[(49, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part11_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part11 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2498, 2514, 2535, 2536, 2567, 2568, 2584, 2589, 2590, 2667, 2689, 2711] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part11, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part8_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part9_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part10_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse57_part11_sub
end ProofLab.Erdos1011N41
