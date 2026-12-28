import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part16 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (365, (1 : Int)), (374, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (438, (1 : Int)), (486, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (502, (1 : Int)), (516, (1 : Int)), (517, (1 : Int)), (518, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (621, (1 : Int)), (630, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (694, (1 : Int)), (742, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (758, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (806, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (822, (1 : Int)), (877, (1 : Int)), (886, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (950, (1 : Int)), (998, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1014, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int)), (1062, (1 : Int)), (1068, (1 : Int))], none, some (71 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part16, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part16,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part17 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (182, (1 : Int)), (238, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (294, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (374, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (438, (1 : Int)), (486, (1 : Int)), (494, (1 : Int)), (502, (1 : Int)), (516, (1 : Int)), (517, (1 : Int)), (518, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (550, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (630, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (694, (1 : Int)), (742, (1 : Int)), (750, (1 : Int)), (758, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (806, (1 : Int)), (814, (1 : Int)), (822, (1 : Int)), (886, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (950, (1 : Int)), (998, (1 : Int)), (1006, (1 : Int)), (1014, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int)), (1062, (1 : Int))], none, some (63 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part17, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part17,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 0, 1, 2, 0, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part16_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse60_part17_sub
end ProofLab.Erdos1011N41
