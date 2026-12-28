import ProofLab.Erdos1011N41S10A5L9R471J85T3Sparse5Part0
import ProofLab.Erdos1011N41S10A5L9R471J85T3Sparse5Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse5 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part3 ++ erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse5, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part3 ++ erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4)))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part3_sub r h
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_subset
end ProofLab.Erdos1011N41
