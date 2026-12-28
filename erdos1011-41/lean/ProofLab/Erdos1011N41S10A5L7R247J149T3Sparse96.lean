import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse96Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse96Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse96Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse96Part3
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse96 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part13 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part14))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse96, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part13 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part14)))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part13_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_part14_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse96_subset
end ProofLab.Erdos1011N41
