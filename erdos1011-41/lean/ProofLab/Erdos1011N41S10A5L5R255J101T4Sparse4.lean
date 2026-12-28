import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/5052 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J101t4_sparse4 : List Erdos1011Row :=
  [⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J101t4_sparse4_eq : erdos1011LP_n41_s10a5l5_R255J101t4_sparse4 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 255 101 4) [1140, 1739, 1741, 1743, 1761, 1763, 1765] := by
  decide +kernel

end ProofLab.Erdos1011N41
