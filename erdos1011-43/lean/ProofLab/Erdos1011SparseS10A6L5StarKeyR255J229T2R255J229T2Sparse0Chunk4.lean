import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4 : List Erdos1011Row :=
  [⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4_eq : erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 255 229 2) [1951, 1958, 1964, 1969, 1980, 1987, 1991, 1998, 2004, 2009, 2022, 2025, 2027, 2044, 2047, 2049, 2056, 2060, 2065, 2076, 2079, 2090, 2108, 2117, 2119, 2133, 2135, 2142, 2151, 2160, 2182, 2185] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 := by
  rw [erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
