import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse60Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse60Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse60Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse60Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse60Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse60Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse60Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse60 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part23 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part24))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse60, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part23 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part24)))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part23_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_part24_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse60_subset
end ProofLab.Erdos1011N41
