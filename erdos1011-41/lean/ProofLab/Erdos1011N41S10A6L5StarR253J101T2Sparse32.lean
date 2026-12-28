import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse32Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse32Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse32Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse32Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse32Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse32Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part20 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part21)))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part20 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part21))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part20_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_part21_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse32_subset
end ProofLab.Erdos1011N41
