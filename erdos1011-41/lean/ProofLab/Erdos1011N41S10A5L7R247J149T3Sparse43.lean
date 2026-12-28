import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part6
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse43Part7
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse43 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part28 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part29 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part30 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part31)))))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse43, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part28 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part29 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part30 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part31))))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part28_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part29_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part30_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part31_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_subset
end ProofLab.Erdos1011N41
