import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part4 : List Erdos1011Row := [⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part4_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1320, 1388, 1401, 1420, 1436, 1465, 1559, 1564, 1635, 1640, 1659, 1662] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part5 : List Erdos1011Row := [⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part5_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1669, 1678, 1773, 1788, 1790, 1806, 1807, 1852, 1946, 1951, 2022, 2027] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part6 : List Erdos1011Row := [⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part6_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2043, 2049, 2056, 2065, 2165, 2166, 2169, 2182, 2191, 2194, 2195, 2209] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part7 : List Erdos1011Row := [⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part7_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2219, 2220, 2223, 2226, 2258, 2279, 2281, 2292, 2400, 2403, 2420, 2425] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part4_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part5_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part6_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_part7_sub
end ProofLab.Erdos1011N41
