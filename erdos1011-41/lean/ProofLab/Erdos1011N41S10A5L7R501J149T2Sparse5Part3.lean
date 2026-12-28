import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part12 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (424, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (548, (1 : Int)), (550, (1 : Int)), (552, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (680, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (804, (1 : Int)), (806, (1 : Int)), (808, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (936, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (1060, (1 : Int)), (1062, (1 : Int)), (1064, (1 : Int)), (1068, (1 : Int)), (1076, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part12, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part12,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part13 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (361, (1 : Int)), (373, (1 : Int)), (377, (1 : Int)), (393, (1 : Int)), (485, (1 : Int)), (489, (1 : Int)), (493, (1 : Int)), (501, (1 : Int)), (505, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (741, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (873, (1 : Int)), (885, (1 : Int)), (889, (1 : Int)), (905, (1 : Int)), (997, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1013, (1 : Int)), (1029, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part13, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part13,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part12_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse5_part13_sub
end ProofLab.Erdos1011N41
