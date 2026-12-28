import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse67Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse67Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse67Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse67Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse67Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse67Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse67 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part20 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part21)))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse67, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part20 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part21))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part20_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_part21_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse67_subset
end ProofLab.Erdos1011N41
