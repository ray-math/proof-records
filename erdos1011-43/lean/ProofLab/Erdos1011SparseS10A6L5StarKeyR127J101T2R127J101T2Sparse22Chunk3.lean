import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk3 : List Erdos1011Row :=
  [⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk3_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [2076, 2092, 2108, 2119, 2135, 2151, 2154, 2155, 2156, 2166, 2167, 2185, 2192, 2197, 2212, 2213, 2219, 2220, 2221, 2280, 2296, 2319, 2378, 2403, 2425, 2441, 2452, 2468, 2484, 2495, 2511, 2527] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse22_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
