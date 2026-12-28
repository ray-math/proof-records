import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part12 : List Erdos1011Row := [⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part12_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part12 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1946, 1951, 1961, 1973, 1991, 2013, 2015, 2016, 2022, 2027, 2030, 2031] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part12, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part13 : List Erdos1011Row := [⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part13_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2038, 2044, 2049, 2056, 2065, 2083, 2096, 2123, 2154, 2155, 2165, 2166] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part13, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part14 : List Erdos1011Row := [⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part14_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part14 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2168, 2169, 2182, 2240, 2258, 2266, 2292, 2319, 2332, 2348, 2359, 2378] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part14, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part15 : List Erdos1011Row := [⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part15_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part15 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [2400, 2408, 2434, 2461, 2474, 2490, 2501, 2506, 2520, 2547, 2559, 2609] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part15, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part15_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part12_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part13_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part14_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse28_part15_sub
end ProofLab.Erdos1011N41
