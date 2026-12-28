import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 6/2893 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse1 : List Erdos1011Row :=
  [⟨[(548, (1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse1_eq : erdos1011LP_n41_s10a5l7_R447J405t3_sparse1 = erdos1011LPSelectRows (erdos1011LPRows 10 7 5 71 21 0 447 405 3) [571, 611, 612, 633, 634, 1613] := by
  decide +kernel

end ProofLab.Erdos1011N41
