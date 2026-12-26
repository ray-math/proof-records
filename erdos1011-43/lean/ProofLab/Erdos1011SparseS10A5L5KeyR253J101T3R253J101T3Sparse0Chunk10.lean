import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk10 : List Erdos1011Row :=
  [⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1956, (1 : Int)), (932, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1988, (1 : Int)), (964, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk10_eq : erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk10 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 253 101 3) [3808, 3809, 3810, 3811, 3812, 3813, 3814, 3815, 3816, 3817, 3818, 3819, 3820, 3821, 3822, 3823, 3824, 3825, 3826, 3827, 3828, 3829, 3830, 3831, 3832, 3833, 3834, 3836, 3838, 3839, 3841, 3845] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk10_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk10) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 := by
  rw [erdos1011LP_s10a5l5_R253J101t3_sparse0_chunk10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
