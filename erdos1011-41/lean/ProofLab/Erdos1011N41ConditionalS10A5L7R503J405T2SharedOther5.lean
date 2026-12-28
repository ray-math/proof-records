import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Other20 : List Erdos1011Row := [⟨[(1261, (-1 : Int)), (1293, (-1 : Int)), (1389, (-1 : Int)), (1421, (-1 : Int)), (1517, (-1 : Int)), (1549, (-1 : Int)), (1641, (-1 : Int)), (1653, (-1 : Int)), (1657, (-1 : Int)), (1673, (-1 : Int)), (1765, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1781, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1893, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1909, (-1 : Int)), (1913, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2037, (-1 : Int)), (2053, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (517, (1 : Int)), (521, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Other20_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Other20, r ∈ n41ConditionalR503Rows := by
  intro r hr
  simp only [n41SharedConditionalS10A5L7R503J405T2Other20,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel

def n41SharedConditionalS10A5L7R503J405T2Other20Row : Erdos1011Row := ⟨[(1261, (-1 : Int)), (1293, (-1 : Int)), (1389, (-1 : Int)), (1421, (-1 : Int)), (1517, (-1 : Int)), (1549, (-1 : Int)), (1641, (-1 : Int)), (1653, (-1 : Int)), (1657, (-1 : Int)), (1673, (-1 : Int)), (1765, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1781, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1893, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1909, (-1 : Int)), (1913, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2037, (-1 : Int)), (2053, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (517, (1 : Int)), (521, (1 : Int))], none, some (6 : Int)⟩
theorem n41SharedConditionalS10A5L7R503J405T2Other20Row_sub : n41SharedConditionalS10A5L7R503J405T2Other20Row ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Other20_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Other20Row_sub
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Other21 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (741, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (869, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (885, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (997, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1013, (1 : Int)), (1029, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Other21_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Other21, r ∈ n41ConditionalR503Rows := by
  intro r hr
  simp only [n41SharedConditionalS10A5L7R503J405T2Other21,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel

def n41SharedConditionalS10A5L7R503J405T2Other21Row : Erdos1011Row := ⟨[(13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (741, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (869, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (885, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (997, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1013, (1 : Int)), (1029, (1 : Int))], none, some (37 : Int)⟩
theorem n41SharedConditionalS10A5L7R503J405T2Other21Row_sub : n41SharedConditionalS10A5L7R503J405T2Other21Row ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Other21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Other21Row_sub
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Other22 : List Erdos1011Row := [⟨[(1262, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1390, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1518, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1653, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1704, (-1 : Int)), (1720, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1908, (-1 : Int)), (1909, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1926, (-1 : Int)), (1934, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2054, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (14, (-1 : Int)), (16, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (262, (1 : Int)), (390, (1 : Int)), (518, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Other22_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Other22, r ∈ n41ConditionalR503Rows := by
  intro r hr
  simp only [n41SharedConditionalS10A5L7R503J405T2Other22,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 2, 1, 0, 0, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel

def n41SharedConditionalS10A5L7R503J405T2Other22Row : Erdos1011Row := ⟨[(1262, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1390, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1518, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1653, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1704, (-1 : Int)), (1720, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1908, (-1 : Int)), (1909, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1926, (-1 : Int)), (1934, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2054, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (14, (-1 : Int)), (16, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (262, (1 : Int)), (390, (1 : Int)), (518, (1 : Int))], none, some (2 : Int)⟩
theorem n41SharedConditionalS10A5L7R503J405T2Other22Row_sub : n41SharedConditionalS10A5L7R503J405T2Other22Row ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Other22_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Other22Row_sub
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Other23 : List Erdos1011Row := [⟨[(1262, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1390, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1518, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1645, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2092, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (262, (1 : Int)), (390, (1 : Int)), (518, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Other23_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Other23, r ∈ n41ConditionalR503Rows := by
  intro r hr
  simp only [n41SharedConditionalS10A5L7R503J405T2Other23,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 0, 2, 1, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel

def n41SharedConditionalS10A5L7R503J405T2Other23Row : Erdos1011Row := ⟨[(1262, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1390, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1518, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1645, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2092, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (262, (1 : Int)), (390, (1 : Int)), (518, (1 : Int))], none, some (2 : Int)⟩
theorem n41SharedConditionalS10A5L7R503J405T2Other23Row_sub : n41SharedConditionalS10A5L7R503J405T2Other23Row ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Other23_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Other23Row_sub
end ProofLab.Erdos1011N41
