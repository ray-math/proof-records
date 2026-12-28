import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part20 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1413, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1540, (-1 : Int)), (1541, (-1 : Int)), (1542, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (262, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part20_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part20, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part20,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part21 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1261, (-1 : Int)), (1293, (-1 : Int)), (1413, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1509, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1524, (-1 : Int)), (1525, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1529, (-1 : Int)), (1541, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1576, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1832, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2041, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2088, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (57, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (246, (1 : Int)), (296, (1 : Int)), (308, (1 : Int)), (310, (1 : Int)), (312, (1 : Int))], none, some (4 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part21_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part21, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part21,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part22 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1261, (-1 : Int)), (1293, (-1 : Int)), (1389, (-1 : Int)), (1398, (-1 : Int)), (1421, (-1 : Int)), (1448, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1517, (-1 : Int)), (1526, (-1 : Int)), (1549, (-1 : Int)), (1576, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1645, (-1 : Int)), (1654, (-1 : Int)), (1677, (-1 : Int)), (1704, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1773, (-1 : Int)), (1782, (-1 : Int)), (1805, (-1 : Int)), (1832, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1901, (-1 : Int)), (1910, (-1 : Int)), (1933, (-1 : Int)), (1960, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2029, (-1 : Int)), (2038, (-1 : Int)), (2061, (-1 : Int)), (2088, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (24, (-1 : Int)), (36, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (246, (1 : Int)), (296, (1 : Int)), (308, (1 : Int)), (310, (1 : Int)), (312, (1 : Int))], none, some (4 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part22_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part22, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part22,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part23 : List Erdos1011Row := [⟨[(1324, (-1 : Int)), (1326, (-1 : Int)), (1397, (-1 : Int)), (1400, (-1 : Int)), (1401, (-1 : Int)), (1448, (-1 : Int)), (1464, (-1 : Int)), (1524, (-1 : Int)), (1525, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1529, (-1 : Int)), (1572, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1653, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1704, (-1 : Int)), (1720, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1909, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1960, (-1 : Int)), (1976, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2041, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int)), (246, (1 : Int)), (294, (1 : Int)), (310, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part23_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part23, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part23,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part20_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part21_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part22_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse3_part23_sub
end ProofLab.Erdos1011N41
