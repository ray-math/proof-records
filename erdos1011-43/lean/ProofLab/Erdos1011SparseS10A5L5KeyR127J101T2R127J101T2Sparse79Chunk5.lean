import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a5l5_R127J101t2_sparse79_chunk5 : List Erdos1011Row :=
  [⟨[(1272, (-1 : Int)), (1300, (-1 : Int)), (1302, (-1 : Int)), (1304, (-1 : Int)), (1332, (-1 : Int)), (1334, (-1 : Int)), (1336, (-1 : Int)), (1364, (-1 : Int)), (1366, (-1 : Int)), (1368, (-1 : Int)), (1400, (-1 : Int)), (1428, (-1 : Int)), (1430, (-1 : Int)), (1432, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1528, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1620, (-1 : Int)), (1656, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1784, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1876, (-1 : Int)), (1912, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2004, (-1 : Int)), (2040, (-1 : Int)), (2068, (-1 : Int)), (2100, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int))], none, some (2 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a5l5_R127J101t2_sparse79_chunk5_eq : erdos1011LP_s10a5l5_R127J101t2_sparse79_chunk5 = erdos1011LPSelectRows (erdos1011LPRows 10 5 5 73 21 0 127 101 2) [3895] := by
  decide +kernel

theorem erdos1011LP_s10a5l5_R127J101t2_sparse79_chunk5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse79_chunk5) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse79_chunk5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
