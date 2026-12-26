import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse19_chunk4 : List Erdos1011Row :=
  [⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse19_chunk4_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse19_chunk4 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [1897, 1929, 1951, 1954, 1961, 1973, 1991, 2027, 2031, 2049, 2065, 2069, 2079, 2097, 2124, 2165, 2167, 2182, 2191, 2192, 2197, 2220, 2222, 2224, 2258, 2266, 2280, 2292, 2296, 2304, 2315, 2332] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse19_chunk4_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse19_chunk4) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse19_chunk4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
