import ProofLab.Erdos1011PricingLPSparse

/- Semantic subset: 7/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t3_sparse88 : List Erdos1011Row :=
  [⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(654, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t3_sparse88_eq : erdos1011LP_s10a6l5star_R127J101t3_sparse88 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 3) [36, 1191, 1193, 1194, 1203, 1835, 1837] := by
  decide +kernel
