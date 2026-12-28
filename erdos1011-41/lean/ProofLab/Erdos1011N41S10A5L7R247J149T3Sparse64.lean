import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part6
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse64Part7
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse64 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part28 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part29 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part30 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part31)))))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse64, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part28 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part29 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part30 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part31))))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part28_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part29_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part30_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_part31_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse64_subset
end ProofLab.Erdos1011N41
