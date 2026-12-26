import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 4/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse90 : List Erdos1011Row :=
  [⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse90_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse90 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [1191, 1436, 1451, 1453] := by
  decide +kernel
