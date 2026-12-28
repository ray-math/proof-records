import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse56Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse56Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse56Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse56Part3
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part12 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part13)))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part12 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part13))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part12_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_part13_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse56_subset
end ProofLab.Erdos1011N41
