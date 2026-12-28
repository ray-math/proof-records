import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 35/984 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l5_R127J101t4_sparse15 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(173, (1 : Int)), (3, (-1 : Int)), (6, (-1 : Int)), (36, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (229, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (230, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (232, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (236, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (244, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (260, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (292, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(230, (2 : Int)), (236, (2 : Int)), (238, (2 : Int)), (244, (2 : Int)), (246, (2 : Int)), (329, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (-1 : Int)), (13, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int)), (237, (1 : Int)), (269, (1 : Int)), (301, (1 : Int)), (333, (1 : Int))], none, some (6 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l5_R127J101t4_sparse15_eq : erdos1011LP_n41_s8l5_R127J101t4_sparse15 = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 127 101 4) [0, 4, 21, 23, 36, 86, 116, 156, 157, 160, 164, 174, 175, 193, 195, 197, 203, 205, 209, 213, 215, 217, 223, 248, 280, 305, 371, 380, 480, 662, 663, 665, 666, 667, 694] := by
  decide +kernel

end ProofLab.Erdos1011N41
