import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse23Part0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse23Part1
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse23Part2
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse23Part3
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse23Part4
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse23Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part21 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part22))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part21 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part22)))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part21_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_part22_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse23_subset
end ProofLab.Erdos1011N41
