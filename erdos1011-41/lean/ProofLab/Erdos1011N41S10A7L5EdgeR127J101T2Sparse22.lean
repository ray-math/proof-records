import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse22Part0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse22Part1
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse22Part2
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse22Part3
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part11 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part12))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part11 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part12)))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part11_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_part12_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_subset
end ProofLab.Erdos1011N41
