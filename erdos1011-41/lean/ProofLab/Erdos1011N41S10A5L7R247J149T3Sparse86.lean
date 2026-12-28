import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse86Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse86Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse86Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse86Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse86Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse86Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse86Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse86 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part24 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part25)))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse86, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part24 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part25))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part24_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_part25_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse86_subset
end ProofLab.Erdos1011N41
