import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part6
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part7
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse87Part8
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse87 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part28 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part29 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part30 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part31 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part32))))))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse87, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part28 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part29 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part30 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part31 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part32)))))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part28_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part29_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part30_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part31_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part32_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_subset
end ProofLab.Erdos1011N41
