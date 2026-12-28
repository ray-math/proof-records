import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse7Part0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse7Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part5 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part5 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part5_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_part6_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse7_subset
end ProofLab.Erdos1011N41
