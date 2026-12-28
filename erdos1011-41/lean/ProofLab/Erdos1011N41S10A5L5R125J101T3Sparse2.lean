import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/5110 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R125J101t3_sparse2 : List Erdos1011Row :=
  [⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R125J101t3_sparse2_eq : erdos1011LP_n41_s10a5l5_R125J101t3_sparse2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 125 101 3) [1140, 1281, 1283, 1285, 1303, 1305, 1307] := by
  decide +kernel

end ProofLab.Erdos1011N41
