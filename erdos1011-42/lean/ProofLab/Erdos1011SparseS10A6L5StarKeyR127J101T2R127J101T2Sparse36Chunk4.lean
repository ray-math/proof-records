import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4 : List Erdos1011Row :=
  [⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [2022, 2030, 2031, 2044, 2060, 2069, 2079, 2101, 2111, 2127, 2142, 2165, 2166, 2182, 2190, 2191, 2193, 2195, 2219, 2220, 2222, 2258, 2280, 2292, 2332, 2347, 2363, 2378, 2400, 2422, 2434, 2457] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
