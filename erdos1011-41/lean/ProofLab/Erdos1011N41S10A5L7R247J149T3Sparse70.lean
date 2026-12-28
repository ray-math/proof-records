import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse70Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse70Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse70Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse70Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse70Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse70Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse70Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse70 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part26 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part27)))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse70, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part26 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part27))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part26_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_part27_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse70_subset
end ProofLab.Erdos1011N41
