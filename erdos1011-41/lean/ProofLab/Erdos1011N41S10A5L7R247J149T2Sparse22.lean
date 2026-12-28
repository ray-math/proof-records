import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse22Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse22Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse22Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse22Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse22Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse22Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse22 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part22 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part23)))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse22, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part22 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part23))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part22_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_part23_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse22_subset
end ProofLab.Erdos1011N41
