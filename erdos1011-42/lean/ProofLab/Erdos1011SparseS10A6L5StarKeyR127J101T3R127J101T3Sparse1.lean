import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 4/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse1 : List Erdos1011Row :=
  [⟨[(884, (1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse1_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [1805, 2220, 2221, 2224] := by
  decide +kernel
