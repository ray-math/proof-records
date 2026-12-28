import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part20 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1262, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1326, (-1 : Int)), (1398, (-1 : Int)), (1413, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1462, (-1 : Int)), (1510, (-1 : Int)), (1518, (-1 : Int)), (1526, (-1 : Int)), (1540, (-1 : Int)), (1541, (-1 : Int)), (1542, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1574, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1654, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1718, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1830, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1910, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1974, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2086, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (310, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part20_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part20, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part20,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 0, 1, 2, 0, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part21 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1293, (-1 : Int)), (1398, (-1 : Int)), (1413, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1462, (-1 : Int)), (1526, (-1 : Int)), (1541, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1590, (-1 : Int)), (1646, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1702, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1830, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1958, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2086, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (9, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (29, (-1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (49, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (182, (1 : Int)), (246, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (310, (1 : Int))], none, some (5 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part21_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part21, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part21,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 0, 1, 2, 2, 2, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part22 : List Erdos1011Row := [⟨[(1261, (-1 : Int)), (1293, (-1 : Int)), (1385, (-1 : Int)), (1397, (-1 : Int)), (1401, (-1 : Int)), (1417, (-1 : Int)), (1509, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1525, (-1 : Int)), (1529, (-1 : Int)), (1541, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1641, (-1 : Int)), (1653, (-1 : Int)), (1657, (-1 : Int)), (1673, (-1 : Int)), (1765, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1781, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1897, (-1 : Int)), (1909, (-1 : Int)), (1913, (-1 : Int)), (1929, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2037, (-1 : Int)), (2053, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (137, (1 : Int)), (261, (1 : Int)), (265, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part22_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part22, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part22,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part20_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part21_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse33_part22_sub
end ProofLab.Erdos1011N41
