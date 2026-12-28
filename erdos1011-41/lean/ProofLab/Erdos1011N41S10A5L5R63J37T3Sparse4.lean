import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 6/5117 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R63J37t3_sparse4 : List Erdos1011Row :=
  [⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R63J37t3_sparse4_eq : erdos1011LP_n41_s10a5l5_R63J37t3_sparse4 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 63 37 3) [1617, 1618, 1929, 1930, 2089, 2090] := by
  decide +kernel

end ProofLab.Erdos1011N41
