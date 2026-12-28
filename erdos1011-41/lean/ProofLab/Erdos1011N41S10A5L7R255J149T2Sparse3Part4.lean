import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part16 : List Erdos1011Row := [⟨[(1389, (-1 : Int)), (1398, (-1 : Int)), (1413, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1462, (-1 : Int)), (1517, (-1 : Int)), (1526, (-1 : Int)), (1541, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1590, (-1 : Int)), (1704, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1832, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1893, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1908, (-1 : Int)), (1909, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1960, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2088, (-1 : Int)), (2100, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (182, (1 : Int)), (237, (1 : Int)), (246, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (310, (1 : Int))], none, some (7 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part16, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part16,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part17 : List Erdos1011Row := [⟨[(1397, (-1 : Int)), (1400, (-1 : Int)), (1401, (-1 : Int)), (1448, (-1 : Int)), (1464, (-1 : Int)), (1524, (-1 : Int)), (1525, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1529, (-1 : Int)), (1572, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1653, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1704, (-1 : Int)), (1720, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1909, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1960, (-1 : Int)), (1976, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int)), (246, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int))], none, some (4 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part17, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part17,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part18 : List Erdos1011Row := [⟨[(1397, (-1 : Int)), (1400, (-1 : Int)), (1401, (-1 : Int)), (1448, (-1 : Int)), (1464, (-1 : Int)), (1509, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1525, (-1 : Int)), (1528, (-1 : Int)), (1529, (-1 : Int)), (1541, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1576, (-1 : Int)), (1592, (-1 : Int)), (1653, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1704, (-1 : Int)), (1720, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1781, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1832, (-1 : Int)), (1848, (-1 : Int)), (1909, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1960, (-1 : Int)), (1976, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2037, (-1 : Int)), (2040, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2088, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int))], none, some (4 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part18, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part18,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part19 : List Erdos1011Row := [⟨[(1385, (-1 : Int)), (1397, (-1 : Int)), (1401, (-1 : Int)), (1417, (-1 : Int)), (1509, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1525, (-1 : Int)), (1529, (-1 : Int)), (1541, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1641, (-1 : Int)), (1653, (-1 : Int)), (1657, (-1 : Int)), (1673, (-1 : Int)), (1765, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1781, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1897, (-1 : Int)), (1909, (-1 : Int)), (1913, (-1 : Int)), (1929, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2037, (-1 : Int)), (2053, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int))], none, some (4 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part19_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part19, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part19,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part16_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part17_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part18_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse3_part19_sub
end ProofLab.Erdos1011N41
