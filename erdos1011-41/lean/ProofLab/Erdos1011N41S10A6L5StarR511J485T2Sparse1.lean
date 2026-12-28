import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 13/5472 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J485t2_sparse1 : List Erdos1011Row :=
  [⟨[(532, (1 : Int)), (45, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(556, (1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J485t2_sparse1_eq : erdos1011LP_n41_s10a6l5star_R511J485t2_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 71 19 2 511 485 2) [875, 940, 1056, 1057, 1058, 1098, 1100, 1101, 2863, 2864, 2865, 2866, 2867] := by
  decide +kernel

end ProofLab.Erdos1011N41
