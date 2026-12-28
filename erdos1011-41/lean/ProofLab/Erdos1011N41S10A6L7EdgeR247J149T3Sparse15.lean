import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse15Part0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse15Part1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse15Part2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse15Part3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse15Part4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse15Part5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse15Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part13 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part14 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part15 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part16 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part17 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part18 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part19 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part20 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part21 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part22 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part23 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part24))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part13 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part14 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part15 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part16 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part17 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part18 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part19 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part20 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part21 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part22 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part23 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part24)))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part23_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part24_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_subset
end ProofLab.Erdos1011N41
