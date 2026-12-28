import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 8/1004 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s8l5_R63J37t4_sparse16 : List Erdos1011Row :=
  [⟨[(204, (1 : Int)), (35, (-1 : Int)), (36, (-1 : Int)), (56, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(212, (1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (56, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s8l5_R63J37t4_sparse16_eq : erdos1011LP_n41_s8l5_R63J37t4_sparse16 = erdos1011LPSelectRows (erdos1011LPRows 8 5 5 39 13 0 63 37 4) [155, 170, 171, 172, 173, 181, 182, 183] := by
  decide +kernel

end ProofLab.Erdos1011N41
