import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk2 : List Erdos1011Row :=
  [⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk2_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [1692, 1714, 1724, 1740, 1756, 1775, 1788, 1790, 1806, 1889, 1900, 1911, 1961, 1991, 2031, 2055, 2062, 2069, 2079, 2101, 2111, 2127, 2143, 2166, 2170, 2190, 2191, 2220, 2222, 2224, 2291, 2347] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk2) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse132_chunk2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
