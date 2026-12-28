import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16 : List Erdos1011Row := [⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2043, 2044, 2046, 2047, 2048, 2049, 2055, 2069, 2079, 2085, 2096, 2101] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17 : List Erdos1011Row := [⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2111, 2123, 2124, 2127, 2143, 2154, 2156, 2166, 2167, 2168, 2169, 2198] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18 : List Erdos1011Row := [⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2209, 2210, 2211, 2212, 2213, 2214, 2215, 2308, 2315, 2332, 2340, 2347] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19 : List Erdos1011Row := [⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2351, 2359, 2363, 2376, 2446, 2459, 2482, 2509, 2565, 2597, 2600, 2607] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19_sub
end ProofLab.Erdos1011N41
