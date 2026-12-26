import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 4/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse27 : List Erdos1011Row :=
  [⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse27_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse27 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [1192, 1860, 1862, 1864] := by
  decide +kernel
