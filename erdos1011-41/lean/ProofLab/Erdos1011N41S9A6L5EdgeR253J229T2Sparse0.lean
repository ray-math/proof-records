import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 34/2257 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a6l5edge_R253J229t2_sparse0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (38, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(374, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (48, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(108, (2 : Int)), (110, (4 : Int)), (116, (2 : Int)), (118, (4 : Int)), (364, (4 : Int)), (366, (6 : Int)), (372, (4 : Int)), (374, (6 : Int)), (585, (2 : Int)), (589, (2 : Int)), (590, (2 : Int)), (598, (2 : Int)), (600, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (78, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a6l5edge_R253J229t2_sparse0_eq : erdos1011LP_n41_s9a6l5edge_R253J229t2_sparse0 = erdos1011LPSelectRows (erdos1011LPRows 9 5 6 55 13 1 253 229 2) [0, 31, 49, 64, 65, 66, 85, 86, 87, 88, 89, 90, 100, 103, 476, 481, 482, 483, 484, 486, 487, 489, 993, 1016, 1035, 1060, 1079, 1100, 1322, 1323, 1324, 1325, 1327, 1331] := by
  decide +kernel

end ProofLab.Erdos1011N41
