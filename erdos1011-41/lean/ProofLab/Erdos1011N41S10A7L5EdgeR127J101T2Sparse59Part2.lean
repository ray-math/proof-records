import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part8 : List Erdos1011Row := [⟨[(1272, (-1 : Int)), (1304, (-1 : Int)), (1336, (-1 : Int)), (1368, (-1 : Int)), (1400, (-1 : Int)), (1432, (-1 : Int)), (1464, (-1 : Int)), (1496, (-1 : Int)), (1528, (-1 : Int)), (1560, (-1 : Int)), (1592, (-1 : Int)), (1624, (-1 : Int)), (1656, (-1 : Int)), (1688, (-1 : Int)), (1720, (-1 : Int)), (1752, (-1 : Int)), (1784, (-1 : Int)), (1816, (-1 : Int)), (1848, (-1 : Int)), (1880, (-1 : Int)), (1912, (-1 : Int)), (1944, (-1 : Int)), (1976, (-1 : Int)), (2008, (-1 : Int)), (2040, (-1 : Int)), (2072, (-1 : Int)), (2104, (-1 : Int)), (2136, (-1 : Int)), (2, (-1 : Int)), (14, (-1 : Int)), (35, (-1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (152, (1 : Int)), (184, (1 : Int)), (216, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part8, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part8,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 2, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part9 : List Erdos1011Row := [⟨[(1262, (-1 : Int)), (1294, (-1 : Int)), (1326, (-1 : Int)), (1358, (-1 : Int)), (1385, (-1 : Int)), (1413, (-1 : Int)), (1417, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1445, (-1 : Int)), (1449, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1477, (-1 : Int)), (1481, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1509, (-1 : Int)), (1513, (-1 : Int)), (1516, (-1 : Int)), (1517, (-1 : Int)), (1518, (-1 : Int)), (1541, (-1 : Int)), (1545, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1573, (-1 : Int)), (1577, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1605, (-1 : Int)), (1609, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1646, (-1 : Int)), (1678, (-1 : Int)), (1710, (-1 : Int)), (1742, (-1 : Int)), (1774, (-1 : Int)), (1806, (-1 : Int)), (1838, (-1 : Int)), (1870, (-1 : Int)), (1893, (-1 : Int)), (1897, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1957, (-1 : Int)), (1961, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1989, (-1 : Int)), (1993, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2053, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2085, (-1 : Int)), (2089, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2117, (-1 : Int)), (2121, (-1 : Int)), (2124, (-1 : Int)), (2125, (-1 : Int)), (2126, (-1 : Int)), (3, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part9, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part9,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 0, 1, 2, 2, 2, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part10 : List Erdos1011Row := [⟨[(1270, (-1 : Int)), (1302, (-1 : Int)), (1334, (-1 : Int)), (1366, (-1 : Int)), (1398, (-1 : Int)), (1430, (-1 : Int)), (1462, (-1 : Int)), (1494, (-1 : Int)), (1526, (-1 : Int)), (1558, (-1 : Int)), (1590, (-1 : Int)), (1622, (-1 : Int)), (1654, (-1 : Int)), (1686, (-1 : Int)), (1718, (-1 : Int)), (1750, (-1 : Int)), (1782, (-1 : Int)), (1814, (-1 : Int)), (1846, (-1 : Int)), (1878, (-1 : Int)), (1910, (-1 : Int)), (1942, (-1 : Int)), (1974, (-1 : Int)), (2006, (-1 : Int)), (2038, (-1 : Int)), (2070, (-1 : Int)), (2102, (-1 : Int)), (2134, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (24, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part10, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part10,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part8_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part9_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse59_part10_sub
end ProofLab.Erdos1011N41
