import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse34Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse34Part1
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part5 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part5 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part5_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_part6_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse34_subset
end ProofLab.Erdos1011N41
