import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse63_part16 : List Erdos1011Row := [⟨[(1385, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1432, (-1 : Int)), (1448, (-1 : Int)), (1449, (-1 : Int)), (1464, (-1 : Int)), (1480, (-1 : Int)), (1481, (-1 : Int)), (1496, (-1 : Int)), (1513, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1560, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1592, (-1 : Int)), (1608, (-1 : Int)), (1641, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1688, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1720, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1752, (-1 : Int)), (1769, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1816, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1848, (-1 : Int)), (1864, (-1 : Int)), (1897, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1944, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1976, (-1 : Int)), (1992, (-1 : Int)), (2025, (-1 : Int)), (2056, (-1 : Int)), (2088, (-1 : Int)), (3, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (36, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (152, (1 : Int)), (184, (1 : Int)), (216, (1 : Int)), (233, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (280, (1 : Int)), (296, (1 : Int)), (297, (1 : Int)), (312, (1 : Int)), (328, (1 : Int)), (329, (1 : Int)), (344, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse63_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse63_part16, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R253J101t2_sparse63_part16,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 0, 1, 0, 0, 1, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse63_part16_sub
end ProofLab.Erdos1011N41
