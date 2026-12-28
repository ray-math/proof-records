import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse10Part0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse10Part1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse10Part2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse10Part3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse10Part4
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part13 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part14 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part15 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part16 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part17 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part13 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part14 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part15 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part16 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part17 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part17_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_part18_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse10_subset
end ProofLab.Erdos1011N41
