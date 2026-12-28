import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse71Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse71Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse71Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse71Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse71Part4
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse71 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part16 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part17)))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse71, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part16 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part17))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part16_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_part17_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse71_subset
end ProofLab.Erdos1011N41
