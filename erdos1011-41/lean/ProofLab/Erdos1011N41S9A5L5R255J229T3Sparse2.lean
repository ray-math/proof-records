import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/2146 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a5l5_R255J229t3_sparse2 : List Erdos1011Row :=
  [⟨[(300, (1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(308, (1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a5l5_R255J229t3_sparse2_eq : erdos1011LP_n41_s9a5l5_R255J229t3_sparse2 = erdos1011LPSelectRows (erdos1011LPRows 9 5 5 55 16 0 255 229 3) [333, 351, 366, 367, 407, 408, 1249] := by
  decide +kernel

end ProofLab.Erdos1011N41
