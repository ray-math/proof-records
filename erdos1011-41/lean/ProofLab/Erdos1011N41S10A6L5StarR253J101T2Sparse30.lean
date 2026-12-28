import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse30Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse30Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse30Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse30Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse30Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse30Part5
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse30Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part23 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part24))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part23 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part24)))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part23_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_part24_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse30_subset
end ProofLab.Erdos1011N41
