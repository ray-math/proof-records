import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse51Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse51Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse51Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse51Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse51Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse51Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse51 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part19 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part20))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse51, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part19 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part20)))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part19_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_part20_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse51_subset
end ProofLab.Erdos1011N41
