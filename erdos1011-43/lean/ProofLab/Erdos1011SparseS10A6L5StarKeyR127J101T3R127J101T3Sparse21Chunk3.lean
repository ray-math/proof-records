import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3 : List Erdos1011Row :=
  [⟨[(69, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [1582, 1593, 1600, 1611, 1622, 1640, 1651, 1662, 1678, 1689, 1705, 1721, 1732, 1748, 1764, 1773, 1783, 1788, 1792, 1808, 1819, 1839, 1857, 1875, 1886, 1904, 1915, 1933, 1951, 1958, 1969, 1980] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
