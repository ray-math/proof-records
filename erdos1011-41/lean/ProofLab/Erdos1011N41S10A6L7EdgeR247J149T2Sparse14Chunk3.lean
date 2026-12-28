import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk3 : List Erdos1011Row :=
  [⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(902, (1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk3_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [1033, 1043, 1044, 1045, 1046, 1047, 1048, 1072, 1076, 1099, 1118, 1119] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk3) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
