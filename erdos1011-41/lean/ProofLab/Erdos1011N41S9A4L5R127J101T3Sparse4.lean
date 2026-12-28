import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/1907 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a4l5_R127J101t3_sparse4 : List Erdos1011Row :=
  [⟨[(276, (1 : Int)), (45, (-1 : Int)), (47, (-1 : Int)), (57, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a4l5_R127J101t3_sparse4_eq : erdos1011LP_n41_s9a4l5_R127J101t3_sparse4 = erdos1011LPSelectRows (erdos1011LPRows 9 5 4 55 17 0 127 101 3) [314, 322, 323, 324, 329, 330, 331] := by
  decide +kernel

end ProofLab.Erdos1011N41
