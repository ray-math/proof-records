import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse20Part0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse20Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part6 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part7)))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part6 ++ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part7))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part6_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_part7_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse20_subset
end ProofLab.Erdos1011N41
