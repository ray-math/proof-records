import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8 : List Erdos1011Row :=
  [⟨[(1880, (1 : Int)), (856, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [4295, 4300, 4302, 4306, 4309, 4311, 4312, 4313, 4314, 4315, 4316, 4317, 4320, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4331, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4344, 4346, 4350, 4353] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
