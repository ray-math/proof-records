import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R255J229t2_sparse4_chunk3 : List Erdos1011Row :=
  [⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R255J229t2_sparse4_chunk3_eq : erdos1011LP_s10a6l5star_R255J229t2_sparse4_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 255 229 2) [2197, 2215, 2222, 2233, 2244, 2291, 2295, 2309, 2315, 2343, 2352, 2368, 2384, 2433, 2440, 2442, 2446, 2453, 2457, 2478, 2483, 2494, 2510, 2526, 2546, 2550, 2555, 2578, 2587, 2592, 2601, 2617] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R255J229t2_sparse4_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R255J229t2_sparse4_chunk3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 := by
  rw [erdos1011LP_s10a6l5star_R255J229t2_sparse4_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
