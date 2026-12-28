import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse99Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse99Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse99Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse99Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse99Part4
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse99 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part17 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse99, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part17 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part17_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_part18_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse99_subset
end ProofLab.Erdos1011N41
