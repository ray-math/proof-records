import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse13Part0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse13Part1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse13Part2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse13Part3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse13Part4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse13Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part13 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part14 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part15 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part16 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part17 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part18 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part19 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part20 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part21 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part22))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part13 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part14 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part15 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part16 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part17 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part18 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part19 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part20 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part21 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part22)))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part21_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part22_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_subset
end ProofLab.Erdos1011N41
