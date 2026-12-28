import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28 : List Erdos1011Row := [⟨[(1389, (-1 : Int)), (1421, (-1 : Int)), (1453, (-1 : Int)), (1485, (-1 : Int)), (1509, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1541, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1573, (-1 : Int)), (1577, (-1 : Int)), (1581, (-1 : Int)), (1605, (-1 : Int)), (1609, (-1 : Int)), (1613, (-1 : Int)), (1641, (-1 : Int)), (1669, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1701, (-1 : Int)), (1705, (-1 : Int)), (1709, (-1 : Int)), (1733, (-1 : Int)), (1737, (-1 : Int)), (1741, (-1 : Int)), (1769, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1829, (-1 : Int)), (1833, (-1 : Int)), (1837, (-1 : Int)), (1861, (-1 : Int)), (1865, (-1 : Int)), (1869, (-1 : Int)), (1893, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1957, (-1 : Int)), (1961, (-1 : Int)), (1965, (-1 : Int)), (1989, (-1 : Int)), (1993, (-1 : Int)), (1997, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2053, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2085, (-1 : Int)), (2089, (-1 : Int)), (2093, (-1 : Int)), (2117, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (68, (-1 : Int)), (79, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int)), (233, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (293, (1 : Int)), (297, (1 : Int)), (301, (1 : Int)), (325, (1 : Int)), (329, (1 : Int)), (333, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 2, 2, 1, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28_sub
end ProofLab.Erdos1011N41
