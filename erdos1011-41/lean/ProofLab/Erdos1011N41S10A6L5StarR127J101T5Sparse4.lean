import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse4Part0
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse4Part1
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse4Part2
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part7 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part8))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part5 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part6 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part7 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part8)))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part7_sub r h
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_part8_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse4_subset
end ProofLab.Erdos1011N41
