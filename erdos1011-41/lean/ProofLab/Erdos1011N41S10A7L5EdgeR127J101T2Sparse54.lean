import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse54Part0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse54Part1
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse54Part2
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse54Part3
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse54Part4
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse54Part5
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse54Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part21 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part22 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part23 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part24 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part25 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part26))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part21 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part22 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part23 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part24 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part25 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part26)))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part25_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_part26_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse54_subset
end ProofLab.Erdos1011N41
