import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse55Part0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse55Part1
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse55Part2
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse55Part3
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse55Part4
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part17 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part17 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part17_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_part18_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse55_subset
end ProofLab.Erdos1011N41
