import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 11/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse73 : List Erdos1011Row :=
  [⟨[(965, (1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse73_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse73 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [2018, 2546, 2547, 2550, 2551, 2553, 2554, 2557, 2854, 2855, 2858] := by
  decide +kernel
