import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse43Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse43Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse43Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse43Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse43Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse43Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part19 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part20))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part19 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part20)))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part19_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_part20_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse43_subset
end ProofLab.Erdos1011N41
