import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 13/5056 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t5_sparse1 : List Erdos1011Row :=
  [⟨[(549, (1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(552, (1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t5_sparse1_eq : erdos1011LP_n41_s10a5l5_R255J229t5_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 255 229 5) [918, 932, 1019, 1024, 1025, 1041, 1046, 1047, 2385, 2386, 2388, 2389, 2392] := by
  decide +kernel

end ProofLab.Erdos1011N41
