import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 7/2197 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s9a5l5_R125J37t2_sparse4 : List Erdos1011Row :=
  [⟨[(488, (1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s9a5l5_R125J37t2_sparse4_eq : erdos1011LP_n41_s9a5l5_R125J37t2_sparse4 = erdos1011LPSelectRows (erdos1011LPRows 9 5 5 55 16 0 125 37 2) [712, 720, 721, 722, 754, 755, 758] := by
  decide +kernel

end ProofLab.Erdos1011N41
