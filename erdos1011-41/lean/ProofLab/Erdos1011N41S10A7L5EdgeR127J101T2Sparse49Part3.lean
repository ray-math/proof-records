import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part12 : List Erdos1011Row := [⟨[(1261, (-1 : Int)), (1293, (-1 : Int)), (1325, (-1 : Int)), (1357, (-1 : Int)), (1389, (-1 : Int)), (1421, (-1 : Int)), (1453, (-1 : Int)), (1485, (-1 : Int)), (1517, (-1 : Int)), (1549, (-1 : Int)), (1581, (-1 : Int)), (1613, (-1 : Int)), (1645, (-1 : Int)), (1677, (-1 : Int)), (1709, (-1 : Int)), (1741, (-1 : Int)), (1773, (-1 : Int)), (1805, (-1 : Int)), (1837, (-1 : Int)), (1869, (-1 : Int)), (1901, (-1 : Int)), (1933, (-1 : Int)), (1965, (-1 : Int)), (1997, (-1 : Int)), (2029, (-1 : Int)), (2061, (-1 : Int)), (2093, (-1 : Int)), (2125, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part12, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part12,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 2, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part13 : List Erdos1011Row := [⟨[(1270, (-1 : Int)), (1302, (-1 : Int)), (1334, (-1 : Int)), (1366, (-1 : Int)), (1398, (-1 : Int)), (1430, (-1 : Int)), (1462, (-1 : Int)), (1494, (-1 : Int)), (1526, (-1 : Int)), (1558, (-1 : Int)), (1590, (-1 : Int)), (1622, (-1 : Int)), (1654, (-1 : Int)), (1686, (-1 : Int)), (1718, (-1 : Int)), (1750, (-1 : Int)), (1782, (-1 : Int)), (1814, (-1 : Int)), (1846, (-1 : Int)), (1878, (-1 : Int)), (1910, (-1 : Int)), (1942, (-1 : Int)), (1974, (-1 : Int)), (2006, (-1 : Int)), (2038, (-1 : Int)), (2070, (-1 : Int)), (2102, (-1 : Int)), (2134, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (24, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part13, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part13,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part12_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse49_part13_sub
end ProofLab.Erdos1011N41
