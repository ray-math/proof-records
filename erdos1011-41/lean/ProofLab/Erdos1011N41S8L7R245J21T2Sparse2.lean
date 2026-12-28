import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 27/630 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l7_R245J21t2_sparse2 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (7, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (6 : Int)⟩,
    ⟨[(4, (1 : Int)), (121, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (121, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (136, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (232, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (244, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(121, (2 : Int)), (142, (2 : Int)), (174, (2 : Int)), (238, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (-1 : Int)), (4, (-1 : Int)), (16, (-1 : Int)), (24, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (57, (-1 : Int)), (246, (1 : Int)), (296, (1 : Int)), (308, (1 : Int)), (310, (1 : Int)), (312, (1 : Int))], none, some (4 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l7_R245J21t2_sparse2_eq : erdos1011LP_n41_s8l7_R245J21t2_sparse2 = erdos1011LPSelectRows (erdos1011LPRows 8 7 4 39 13 0 245 21 2) [0, 1, 11, 19, 21, 52, 55, 56, 76, 77, 84, 97, 98, 108, 109, 126, 139, 140, 142, 148, 208, 225, 227, 235, 328, 474, 495] := by
  decide +kernel

end ProofLab.Erdos1011N41
