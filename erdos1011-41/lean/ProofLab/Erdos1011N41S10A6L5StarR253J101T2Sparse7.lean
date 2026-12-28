import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse7Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse7Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse7Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse7Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse7Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse7Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part21 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part22))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part21 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part22)))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part21_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_part22_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse7_subset
end ProofLab.Erdos1011N41
