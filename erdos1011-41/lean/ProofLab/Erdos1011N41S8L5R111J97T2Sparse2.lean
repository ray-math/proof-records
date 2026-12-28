import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/994 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l5_R111J97t2_sparse2 : List Erdos1011Row :=
  [⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(184, (1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (46, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(212, (1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (56, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l5_R111J97t2_sparse2_eq : erdos1011LP_n41_s8l5_R111J97t2_sparse2 = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 111 97 2) [36, 130, 173, 181, 182, 187, 189, 663] := by
  decide +kernel

end ProofLab.Erdos1011N41
