import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3 : List Erdos1011Row :=
  [⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [2182, 2191, 2192, 2194, 2197, 2220, 2223, 2240, 2261, 2280, 2292, 2299, 2310, 2315, 2342, 2353, 2369, 2378, 2385, 2403, 2425, 2441, 2452, 2468, 2484, 2495, 2511, 2527, 2538, 2554, 2586, 2602] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
