import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse114Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse114Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse114 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part6 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part7)))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse114, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part6 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part7))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part6_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_part7_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse114_subset
end ProofLab.Erdos1011N41
