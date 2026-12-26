import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse56_chunk3 : List Erdos1011Row :=
  [⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse56_chunk3_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse56_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [1682, 1698, 1710, 1735, 1774, 1788, 1792, 1806, 1835, 1852, 1864, 1867, 1879, 1896, 1946, 1965, 2022, 2031, 2047, 2056, 2069, 2085, 2097, 2122, 2165, 2166, 2182, 2190, 2192, 2197, 2219, 2220] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse56_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse56_chunk3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse56_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
