import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse38Part0
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse38Part1
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse38Part2
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse38Part3
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse38Part4
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse38Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part8 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part9 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part10 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part11 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part16 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part17 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part18 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part19 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part20 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part21)))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part8 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part9 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part10 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part11 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part16 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part17 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part18 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part19 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part20 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part21))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part20_sub r h
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part21_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_subset
end ProofLab.Erdos1011N41
