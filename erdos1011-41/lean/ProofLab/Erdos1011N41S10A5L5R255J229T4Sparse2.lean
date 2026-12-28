import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41

/- Semantic subset: 10/5056 literal base rows. -/

set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t4_sparse2 : List Erdos1011Row :=
  [⟨[(580, (1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t4_sparse2_eq : erdos1011LP_n41_s10a5l5_R255J229t4_sparse2 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 71 21 0 255 229 4) [1008, 1055, 1057, 1058, 1066, 1068, 1069, 2390, 2391, 2392] := by
  decide +kernel

end ProofLab.Erdos1011N41
