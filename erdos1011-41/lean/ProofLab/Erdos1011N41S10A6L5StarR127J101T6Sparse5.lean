import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/5597 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t6_sparse5 : List Erdos1011Row :=
  [⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t6_sparse5_eq : erdos1011LP_n41_s10a6l5star_R127J101t6_sparse5 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 71 19 2 127 101 6) [1210, 1889, 1891, 1893, 2347, 2350, 2353] := by
  decide +kernel

end ProofLab.Erdos1011N41
