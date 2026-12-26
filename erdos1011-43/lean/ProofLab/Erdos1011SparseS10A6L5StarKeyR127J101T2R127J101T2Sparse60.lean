import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 11/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse60 : List Erdos1011Row :=
  [⟨[(840, (1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse60_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse60 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [1653, 2577, 2579, 2581, 2583, 2584, 2586, 2588, 2856, 2857, 2858] := by
  decide +kernel
