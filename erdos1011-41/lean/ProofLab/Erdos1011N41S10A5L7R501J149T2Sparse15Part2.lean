import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part8 : List Erdos1011Row := [⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part8_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [1610] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part9 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (424, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (548, (1 : Int)), (550, (1 : Int)), (552, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (680, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (804, (1 : Int)), (806, (1 : Int)), (808, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (936, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (1060, (1 : Int)), (1062, (1 : Int)), (1064, (1 : Int)), (1068, (1 : Int)), (1076, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part9,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part9_sub
end ProofLab.Erdos1011N41
