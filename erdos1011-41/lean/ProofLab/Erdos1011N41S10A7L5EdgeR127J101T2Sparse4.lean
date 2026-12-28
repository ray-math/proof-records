import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part0
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part1
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part2
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part3
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part4
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part5
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part6
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse4Part7
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part21 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part22 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part23 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part24 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part25 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part26 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part27 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part28 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part29 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part30 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part31)))))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part0 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part1 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part2 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part3 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part4 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part5 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part6 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part7 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part8 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part9 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part10 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part11 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part12 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part13 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part14 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part15 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part16 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part17 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part18 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part19 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part20 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part21 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part22 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part23 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part24 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part25 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part26 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part27 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part28 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part29 ++ (erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part30 ++ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part31))))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part28_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part29_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part30_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_part31_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse4_subset
end ProofLab.Erdos1011N41
