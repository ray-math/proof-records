import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/2232 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse7 : List Erdos1011Row :=
  [⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(294, (1 : Int)), (16, (-1 : Int)), (17, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(300, (1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse7_eq : erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse7 = erdos1011LPSelectRows (erdos1011LPRows 9 5 6 55 13 1 255 229 2) [88, 319, 334, 349, 350, 383, 384] := by
  decide +kernel

end ProofLab.Erdos1011N41
