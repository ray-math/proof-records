import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse64Part0
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse64Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part3 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part4))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part0 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part1 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part2 ++ (erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part3 ++ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part4)))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part3_sub r h
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_part4_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse64_subset
end ProofLab.Erdos1011N41
