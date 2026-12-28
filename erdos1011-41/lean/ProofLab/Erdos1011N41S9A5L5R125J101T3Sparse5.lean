import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 13/2200 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a5l5_R125J101t3_sparse5 : List Erdos1011Row :=
  [⟨[(332, (1 : Int)), (35, (-1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(340, (1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a5l5_R125J101t3_sparse5_eq : erdos1011LP_n41_s9a5l5_R125J101t3_sparse5 = erdos1011LPSelectRows (erdos1011LPRows 9 5 5 55 16 0 125 101 3) [405, 417, 418, 419, 421, 422, 434, 446, 447, 448, 450, 451, 1245] := by
  decide +kernel

end ProofLab.Erdos1011N41
