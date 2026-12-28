import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse103Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse103Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse103Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse103Part3
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse103 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part11 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part12))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse103, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part11 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part12)))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part11_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_part12_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse103_subset
end ProofLab.Erdos1011N41
