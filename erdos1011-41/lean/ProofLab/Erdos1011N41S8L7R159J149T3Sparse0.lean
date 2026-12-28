import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 30/639 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l7_R159J149t3_sparse0 : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (6 : Int)⟩,
    ⟨[(15, (1 : Int)), (134, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (166, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(134, (1 : Int)), (140, (1 : Int)), (166, (1 : Int)), (172, (1 : Int)), (249, (2 : Int)), (265, (2 : Int)), (312, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (57, (-2 : Int)), (67, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (46, (-1 : Int)), (246, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int))], none, some (4 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l7_R159J149t3_sparse0_eq : erdos1011LP_n41_s8l7_R159J149t3_sparse0 = erdos1011LPSelectRows (erdos1011LPRows 8 7 4 39 13 0 159 149 3) [0, 1, 11, 21, 26, 36, 52, 56, 82, 90, 101, 105, 149, 157, 160, 161, 178, 180, 182, 205, 213, 220, 227, 235, 237, 239, 309, 473, 477, 490] := by
  decide +kernel

end ProofLab.Erdos1011N41
