import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/2167 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a5l5_R239J101t2_sparse1 : List Erdos1011Row :=
  [⟨[(404, (1 : Int)), (45, (-1 : Int)), (48, (-1 : Int)), (58, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(428, (1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a5l5_R239J101t2_sparse1_eq : erdos1011LP_n41_s9a5l5_R239J101t2_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 9 5 5 55 16 0 239 101 2) [533, 572, 646, 647, 650, 674, 676, 678] := by
  decide +kernel

end ProofLab.Erdos1011N41
