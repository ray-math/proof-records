import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7 : List Erdos1011Row :=
  [⟨[(1165, (-1 : Int)), (1285, (-1 : Int)), (1288, (-1 : Int)), (1289, (-1 : Int)), (1293, (-1 : Int)), (1398, (-1 : Int)), (1446, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1645, (-1 : Int)), (1654, (-1 : Int)), (1677, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1910, (-1 : Int)), (1958, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1165, (-1 : Int)), (1293, (-1 : Int)), (1416, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1928, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (57, (-1 : Int)), (89, (-1 : Int)), (237, (1 : Int)), (246, (1 : Int))], none, some (1 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7_eq : erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7 = erdos1011LPSelectRows (erdos1011LPRows 10 9 5 71 21 0 223 85 2) [1430, 1432] := by
  decide +kernel

theorem erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7) :
    r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 2 := by
  rw [erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
