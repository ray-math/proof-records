import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 13/5056 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t4_sparse3 : List Erdos1011Row :=
  [⟨[(552, (1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(580, (1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t4_sparse3_eq : erdos1011LP_n41_s10a5l5_R255J229t4_sparse3 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 255 229 4) [932, 1008, 1033, 1035, 1036, 1041, 1046, 1047, 2388, 2389, 2390, 2391, 2392] := by
  decide +kernel

end ProofLab.Erdos1011N41
