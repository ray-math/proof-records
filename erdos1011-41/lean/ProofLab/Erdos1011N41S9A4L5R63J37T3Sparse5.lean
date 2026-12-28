import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/1927 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a4l5_R63J37t3_sparse5 : List Erdos1011Row :=
  [⟨[(296, (1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a4l5_R63J37t3_sparse5_eq : erdos1011LP_n41_s9a4l5_R63J37t3_sparse5 = erdos1011LPSelectRows (erdos1011LPRows 9 5 4 55 17 0 63 37 3) [342, 350, 351, 352, 384, 385, 388] := by
  decide +kernel

end ProofLab.Erdos1011N41
