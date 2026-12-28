import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse35Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse35Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse35Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse35Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse35Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse35Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse35Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse35 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part23 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part24))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse35, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part23 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part24)))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part23_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_part24_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse35_subset
end ProofLab.Erdos1011N41
