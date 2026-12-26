import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5 : List Erdos1011Row :=
  [⟨[(69, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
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
    ⟨[(69, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [2151, 2165, 2166, 2170, 2185, 2190, 2191, 2194, 2197, 2219, 2220, 2223, 2258, 2280, 2296, 2320, 2403, 2414, 2425, 2441, 2452, 2468, 2484, 2495, 2511, 2527, 2538, 2554, 2570, 2586, 2602, 2618] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
