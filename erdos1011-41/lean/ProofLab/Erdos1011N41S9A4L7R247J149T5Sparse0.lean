import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 32/1209 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a4l7_R247J149t5_sparse0 : List Erdos1011Row :=
  [⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (388, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (420, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (1 : Int)), (140, (1 : Int)), (172, (1 : Int)), (249, (2 : Int)), (358, (1 : Int)), (366, (3 : Int)), (377, (2 : Int)), (388, (1 : Int)), (396, (3 : Int)), (398, (2 : Int)), (420, (1 : Int)), (428, (3 : Int)), (430, (2 : Int)), (489, (2 : Int)), (493, (2 : Int)), (501, (2 : Int)), (504, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (78, (-2 : Int))], none, some (-15 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a4l7_R247J149t5_sparse0_eq : erdos1011LP_n41_s9a4l7_R247J149t5_sparse0 = erdos1011LPSelectRows (erdos1011LPRows 9 7 4 55 17 0 247 149 5) [2, 22, 32, 49, 58, 66, 74, 80, 101, 125, 140, 191, 279, 293, 294, 313, 318, 339, 340, 341, 351, 357, 367, 368, 369, 372, 415, 421, 443, 455, 592, 756] := by
  decide +kernel

end ProofLab.Erdos1011N41
