import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6 : List Erdos1011Row :=
  [⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1957, (1 : Int)), (933, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2117, (1 : Int)), (1093, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2132, (1 : Int)), (1108, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [4313, 4315, 4316, 4317, 4319, 4322, 4324, 4326, 4327, 4328, 4330, 4333, 4335, 4337, 4338, 4339, 4344, 4350, 4352, 4355, 4357, 4359, 4360, 4361, 4363, 4366, 4368, 4370, 4371, 4372, 4374, 4378] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
