import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part6
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse42Part7
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse42 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part27 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part28))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse42, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part27 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part28)))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part27_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_part28_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse42_subset
end ProofLab.Erdos1011N41
