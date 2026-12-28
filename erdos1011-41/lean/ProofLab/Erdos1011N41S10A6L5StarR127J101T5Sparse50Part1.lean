import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part4 : List Erdos1011Row := [⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part4_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1558, 1637, 1659, 1668, 1675, 1679, 1773, 1774, 1775, 1788, 1789, 1790] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part5 : List Erdos1011Row := [⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part5_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1806, 1807, 1851, 1948, 2021, 2043, 2055, 2059, 2166, 2167, 2169, 2183] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part6 : List Erdos1011Row := [⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part6_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2190, 2191, 2194, 2195, 2216, 2220, 2222, 2223, 2234, 2259, 2281, 2297] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part7 : List Erdos1011Row := [⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part7_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2301, 2398, 2420, 2432, 2436, 2443, 2533, 2549, 2556, 2581, 2584, 2588] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse50_part7_sub
end ProofLab.Erdos1011N41
