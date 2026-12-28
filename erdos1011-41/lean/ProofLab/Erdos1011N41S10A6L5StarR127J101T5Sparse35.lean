import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse35Part0
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse35Part1
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse35Part2
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part7 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part8 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part9)))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part7 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part8 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part9))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part8_sub r h
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_part9_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse35_subset
end ProofLab.Erdos1011N41
