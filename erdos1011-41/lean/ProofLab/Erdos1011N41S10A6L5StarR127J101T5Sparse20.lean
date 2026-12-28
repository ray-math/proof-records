import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse20Part0
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse20Part1
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse20Part2
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse20Part3
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse20Part4
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part7 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part8 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part9 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part10 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part11 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part12 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part13 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part14 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part15 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part16 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part17 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part7 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part8 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part9 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part10 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part11 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part12 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part13 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part14 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part15 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part16 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part17 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part17_sub r h
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_part18_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse20_subset
end ProofLab.Erdos1011N41
