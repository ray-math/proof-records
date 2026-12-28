import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8_part8 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (678, (1 : Int)), (684, (1 : Int)), (686, (1 : Int)), (694, (1 : Int)), (806, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (822, (1 : Int)), (934, (1 : Int)), (940, (1 : Int)), (942, (1 : Int)), (950, (1 : Int)), (1062, (1 : Int)), (1068, (1 : Int)), (1070, (1 : Int)), (1078, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8_part8, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8_part8,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse8_part8_sub
end ProofLab.Erdos1011N41
