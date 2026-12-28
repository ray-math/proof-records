import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk7 : List Erdos1011Row :=
  [⟨[(1294, (1 : Int)), (270, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1324, (1 : Int)), (300, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1326, (1 : Int)), (302, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk7_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk7 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [2300, 2301, 2302, 2339, 2352, 2356, 2357, 2397, 2410, 2414, 2415, 2455] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk7) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
