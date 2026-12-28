import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/5052 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J101t4_sparse6 : List Erdos1011Row :=
  [⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J101t4_sparse6_eq : erdos1011LP_n41_s10a5l5_R255J101t4_sparse6 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 255 101 4) [1122, 1140, 1252, 1254, 1256, 1281, 1283, 1285] := by
  decide +kernel

end ProofLab.Erdos1011N41
