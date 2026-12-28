import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/2910 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t4_sparse2 : List Erdos1011Row :=
  [⟨[(932, (1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t4_sparse2_eq : erdos1011LP_n41_s10a5l7_R501J149t4_sparse2 = erdos1011LPSelectRows (erdos1011LPRows 10 7 5 71 21 0 501 149 4) [1101, 1109, 1110, 1111, 1123, 1124, 1125] := by
  decide +kernel

end ProofLab.Erdos1011N41
