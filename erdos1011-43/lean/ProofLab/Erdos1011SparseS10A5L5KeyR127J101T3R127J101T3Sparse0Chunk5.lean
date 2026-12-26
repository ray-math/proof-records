import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5 : List Erdos1011Row :=
  [⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5_eq : erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 3) [1642, 1656, 1668, 1681, 1688, 1695, 1706, 1713, 1724, 1735, 1742, 1753, 1764, 1775, 1782, 1789, 1800, 1807, 1818, 1829, 1836, 1847, 1858, 1863, 1874, 1887, 1898, 1909, 1920, 1928, 1937, 1939] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
