import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse40Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse40Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse40Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse40Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse40Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse40Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part19 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part20))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part19 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part20)))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part19_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_part20_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse40_subset
end ProofLab.Erdos1011N41
