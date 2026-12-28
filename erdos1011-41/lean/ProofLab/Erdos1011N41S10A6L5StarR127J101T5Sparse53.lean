import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse53Part0
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse53Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part5 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part3 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part4 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part5 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part5_sub r h
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_part6_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse53_subset
end ProofLab.Erdos1011N41
