import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 12/981 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l5_R127J37t3_sparse0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (8 : Int)⟩,
    ⟨[(229, (1 : Int)), (7, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(232, (1 : Int)), (27, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(137, (1 : Int)), (230, (1 : Int)), (233, (1 : Int)), (236, (1 : Int)), (244, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (3 : Int)), (292, (1 : Int)), (329, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-10 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l5_R127J37t3_sparse0_eq : erdos1011LP_n41_s8l5_R127J37t3_sparse0 = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 127 37 3) [56, 192, 196, 200, 201, 226, 234, 239, 241, 365, 368, 498] := by
  decide +kernel

end ProofLab.Erdos1011N41
