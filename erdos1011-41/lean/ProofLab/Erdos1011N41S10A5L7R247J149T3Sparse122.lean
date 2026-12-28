import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse122Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse122Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse122Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse122Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse122Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse122Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse122 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part20 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part21)))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse122, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part20 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part21))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part20_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_part21_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse122_subset
end ProofLab.Erdos1011N41
