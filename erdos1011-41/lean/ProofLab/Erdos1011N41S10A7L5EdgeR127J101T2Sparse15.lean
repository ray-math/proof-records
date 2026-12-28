import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse15Part0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse15Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part5 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part5 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part5_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_part6_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse15_subset
end ProofLab.Erdos1011N41
