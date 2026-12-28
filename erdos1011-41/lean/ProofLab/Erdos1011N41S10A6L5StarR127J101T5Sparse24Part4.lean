import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part16 : List Erdos1011Row := [⟨[(59, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(998, (1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part16_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part16 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2106, 2133, 2142, 2160, 2164, 2165, 2166, 2168, 2169, 2170, 2174, 2182] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part16, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part17 : List Erdos1011Row := [⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part17_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part17 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2185, 2191, 2192, 2194, 2200, 2208, 2214, 2219, 2220, 2221, 2223, 2224] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part17, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part17_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part18 : List Erdos1011Row := [⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part18_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part18 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2226, 2232, 2240, 2258, 2261, 2272, 2280, 2296, 2310, 2326, 2342, 2369] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part18, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part18_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part19 : List Erdos1011Row := [⟨[(59, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part19_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part19 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2385, 2400, 2422, 2438, 2461, 2520, 2534, 2535, 2536, 2547, 2567, 2579] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part19_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part19, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part19_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part16_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part17_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part18_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse24_part19_sub
end ProofLab.Erdos1011N41
