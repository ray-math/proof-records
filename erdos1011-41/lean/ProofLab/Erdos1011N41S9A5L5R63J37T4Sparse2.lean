import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/2207 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a5l5_R63J37t4_sparse2 : List Erdos1011Row :=
  [⟨[(424, (1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a5l5_R63J37t4_sparse2_eq : erdos1011LP_n41_s9a5l5_R63J37t4_sparse2 = erdos1011LPSelectRows (erdos1011LPRows 9 5 5 55 16 0 63 37 4) [561, 628, 629, 632, 639, 640, 643] := by
  decide +kernel

end ProofLab.Erdos1011N41
