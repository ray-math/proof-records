import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/5107 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R111J37t2_sparse3 : List Erdos1011Row :=
  [⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R111J37t2_sparse3_eq : erdos1011LP_n41_s10a5l5_R111J37t2_sparse3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 111 37 2) [1164, 1179, 1779, 1781, 1783, 1804, 1806, 1808] := by
  decide +kernel

end ProofLab.Erdos1011N41
