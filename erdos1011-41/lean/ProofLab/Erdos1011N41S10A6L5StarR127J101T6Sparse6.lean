import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t6_sparse6 : List Erdos1011Row :=
  [⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t6_sparse6_eq : erdos1011LP_n41_s10a6l5star_R127J101t6_sparse6 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 71 19 2 127 101 6) [1192, 1210, 1502, 1504, 1506, 1860, 1862, 1864] := by
  decide +kernel

end ProofLab.Erdos1011N41
