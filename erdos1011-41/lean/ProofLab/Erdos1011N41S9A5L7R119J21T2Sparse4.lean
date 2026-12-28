import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/1305 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a5l7_R119J21t2_sparse4 : List Erdos1011Row :=
  [⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(294, (1 : Int)), (16, (-1 : Int)), (17, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(308, (1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a5l7_R119J21t2_sparse4_eq : erdos1011LP_n41_s9a5l7_R119J21t2_sparse4 = erdos1011LPSelectRows (erdos1011LPRows 9 7 5 55 16 0 119 21 2) [74, 231, 245, 246, 249, 250, 259, 260] := by
  decide +kernel

end ProofLab.Erdos1011N41
