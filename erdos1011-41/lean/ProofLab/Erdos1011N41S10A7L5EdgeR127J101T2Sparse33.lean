import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse33Part0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse33Part1
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse33Part2
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse33Part3
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse33Part4
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse33Part5
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse33Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part21 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part22 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part23 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part24 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part25 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part26 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part27)))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part21 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part22 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part23 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part24 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part25 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part26 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part27))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part26_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_part27_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse33_subset
end ProofLab.Erdos1011N41
