import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse95Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse95Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse95Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse95Part3
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse95 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part14 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part15)))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse95, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part14 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part15))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part14_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_part15_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse95_subset
end ProofLab.Erdos1011N41
