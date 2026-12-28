import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12 : List Erdos1011Row := [⟨[(2126, (1 : Int)), (1102, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2134, (1 : Int)), (1110, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 127)) [305, 307] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13 : List Erdos1011Row := [⟨[(1272, (-1 : Int)), (1285, (-1 : Int)), (1288, (-1 : Int)), (1289, (-1 : Int)), (1293, (-1 : Int)), (1304, (-1 : Int)), (1317, (-1 : Int)), (1320, (-1 : Int)), (1321, (-1 : Int)), (1325, (-1 : Int)), (1336, (-1 : Int)), (1349, (-1 : Int)), (1352, (-1 : Int)), (1353, (-1 : Int)), (1357, (-1 : Int)), (1368, (-1 : Int)), (1389, (-1 : Int)), (1421, (-1 : Int)), (1453, (-1 : Int)), (1485, (-1 : Int)), (1509, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1528, (-1 : Int)), (1541, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1560, (-1 : Int)), (1573, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1581, (-1 : Int)), (1592, (-1 : Int)), (1605, (-1 : Int)), (1608, (-1 : Int)), (1609, (-1 : Int)), (1613, (-1 : Int)), (1624, (-1 : Int)), (1656, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1688, (-1 : Int)), (1701, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1709, (-1 : Int)), (1720, (-1 : Int)), (1733, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1741, (-1 : Int)), (1752, (-1 : Int)), (1784, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1816, (-1 : Int)), (1829, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1837, (-1 : Int)), (1848, (-1 : Int)), (1861, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1869, (-1 : Int)), (1880, (-1 : Int)), (1893, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1912, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1944, (-1 : Int)), (1957, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1965, (-1 : Int)), (1976, (-1 : Int)), (1989, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (1997, (-1 : Int)), (2008, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2040, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2072, (-1 : Int)), (2085, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2093, (-1 : Int)), (2104, (-1 : Int)), (2117, (-1 : Int)), (2120, (-1 : Int)), (2121, (-1 : Int)), (2125, (-1 : Int)), (2136, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (68, (-1 : Int)), (79, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 2, 2, 1, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14 : List Erdos1011Row := [⟨[(1262, (-1 : Int)), (1294, (-1 : Int)), (1326, (-1 : Int)), (1358, (-1 : Int)), (1390, (-1 : Int)), (1422, (-1 : Int)), (1454, (-1 : Int)), (1486, (-1 : Int)), (1518, (-1 : Int)), (1550, (-1 : Int)), (1582, (-1 : Int)), (1614, (-1 : Int)), (1646, (-1 : Int)), (1678, (-1 : Int)), (1710, (-1 : Int)), (1742, (-1 : Int)), (1774, (-1 : Int)), (1806, (-1 : Int)), (1838, (-1 : Int)), (1870, (-1 : Int)), (1902, (-1 : Int)), (1934, (-1 : Int)), (1966, (-1 : Int)), (1998, (-1 : Int)), (2030, (-1 : Int)), (2062, (-1 : Int)), (2094, (-1 : Int)), (2126, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (14, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15 : List Erdos1011Row := [⟨[(1261, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1325, (-1 : Int)), (1326, (-1 : Int)), (1356, (-1 : Int)), (1357, (-1 : Int)), (1358, (-1 : Int)), (1389, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1517, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1645, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1773, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1901, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2029, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2124, (-1 : Int)), (2125, (-1 : Int)), (2126, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 1, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15_sub
end ProofLab.Erdos1011N41
