import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part6
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse34Part7
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse34 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part28 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part29)))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse34, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part23 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part24 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part25 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part26 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part27 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part28 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part29))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part28_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part29_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_subset
end ProofLab.Erdos1011N41
