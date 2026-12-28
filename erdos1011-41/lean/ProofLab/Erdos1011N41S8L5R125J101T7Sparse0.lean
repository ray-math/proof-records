import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 29/997 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l5_R125J101t7_sparse0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (236, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (244, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (2 : Int)), (118, (2 : Int)), (201, (1 : Int)), (236, (2 : Int)), (238, (4 : Int)), (244, (2 : Int)), (246, (4 : Int)), (265, (1 : Int)), (297, (1 : Int)), (325, (1 : Int)), (326, (1 : Int)), (328, (1 : Int)), (329, (3 : Int)), (333, (1 : Int)), (334, (1 : Int)), (342, (1 : Int)), (344, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-9 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l5_R125J101t7_sparse0_eq : erdos1011LP_n41_s8l5_R125J101t7_sparse0 = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 125 101 7) [0, 11, 23, 36, 46, 47, 69, 152, 203, 209, 210, 213, 239, 296, 346, 349, 359, 368, 370, 380, 392, 411, 429, 479, 662, 663, 665, 666, 667] := by
  decide +kernel

end ProofLab.Erdos1011N41
