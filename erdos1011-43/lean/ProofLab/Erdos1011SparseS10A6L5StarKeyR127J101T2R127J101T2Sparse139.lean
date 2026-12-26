import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 7/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse139 : List Erdos1011Row :=
  [⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(750, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse139_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse139 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [36, 1380, 1386, 1387, 1401, 1402, 1411] := by
  decide +kernel
