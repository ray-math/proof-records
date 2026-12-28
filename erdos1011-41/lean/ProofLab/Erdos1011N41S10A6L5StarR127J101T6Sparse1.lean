import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t6_sparse1 : List Erdos1011Row :=
  [⟨[(744, (1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t6_sparse1_eq : erdos1011LP_n41_s10a6l5star_R127J101t6_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 71 19 2 127 101 6) [1389, 1397, 1398, 1399, 1431, 1432, 1435] := by
  decide +kernel

end ProofLab.Erdos1011N41
