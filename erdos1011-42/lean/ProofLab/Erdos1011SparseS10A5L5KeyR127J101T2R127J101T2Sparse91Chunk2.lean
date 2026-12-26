import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t2_sparse91_chunk2 : List Erdos1011Row :=
  [⟨[(884, (1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t2_sparse91_chunk2_eq : erdos1011LP_s10a5l5_R127J101t2_sparse91_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 2) [1655, 1670, 1706, 1740, 1751, 1762, 1800, 1834, 1845, 1856, 1876, 1897, 1915, 1924, 1940, 1954, 1965, 1980, 1986, 1990, 2001, 2012, 2029, 2031, 2048, 2071, 2089, 2091, 2113, 2133, 2147, 2148] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t2_sparse91_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse91_chunk2) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse91_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
