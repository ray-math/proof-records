import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 6/4214 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a4l5_R253J101t3_sparse3 : List Erdos1011Row :=
  [⟨[(452, (1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a4l5_R253J101t3_sparse3_eq : erdos1011LP_n41_s10a4l5_R253J101t3_sparse3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 4 71 21 0 253 101 3) [660, 669, 670, 676, 677, 1598] := by
  decide +kernel

end ProofLab.Erdos1011N41
