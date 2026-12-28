import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/5110 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R125J101t3_sparse3 : List Erdos1011Row :=
  [⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R125J101t3_sparse3_eq : erdos1011LP_n41_s10a5l5_R125J101t3_sparse3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 125 101 3) [1179, 1197, 1212, 1213, 1214, 1253, 1254, 1257] := by
  decide +kernel

end ProofLab.Erdos1011N41
