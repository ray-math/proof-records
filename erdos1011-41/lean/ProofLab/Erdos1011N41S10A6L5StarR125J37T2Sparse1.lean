import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/5607 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J37t2_sparse1 : List Erdos1011Row :=
  [⟨[(741, (1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J37t2_sparse1_eq : erdos1011LP_n41_s10a6l5star_R125J37t2_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 71 19 2 125 37 2) [1381, 1436, 1442, 1443, 1446, 1458, 1459, 1460] := by
  decide +kernel

end ProofLab.Erdos1011N41
