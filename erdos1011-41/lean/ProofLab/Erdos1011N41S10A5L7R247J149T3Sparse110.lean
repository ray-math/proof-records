import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse110Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse110Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse110Part2
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse110 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part10 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part11)))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse110, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part10 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part11))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part10_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_part11_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse110_subset
end ProofLab.Erdos1011N41
