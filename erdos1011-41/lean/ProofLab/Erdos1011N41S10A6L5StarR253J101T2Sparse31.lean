import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse31Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse31Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse31Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse31Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse31Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse31Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part21 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part22))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part21 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part22)))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part21_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_part22_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse31_subset
end ProofLab.Erdos1011N41
