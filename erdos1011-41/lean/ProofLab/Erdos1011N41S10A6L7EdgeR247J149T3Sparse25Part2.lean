import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25_part8 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (35, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (621, (1 : Int)), (645, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (749, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (877, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (1005, (1 : Int)), (1029, (1 : Int)), (1033, (1 : Int)), (1037, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25_part8, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25_part8,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse25_part8_sub
end ProofLab.Erdos1011N41
