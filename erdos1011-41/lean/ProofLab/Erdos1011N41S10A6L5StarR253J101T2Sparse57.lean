import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse57Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse57Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse57Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse57Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse57Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse57Part5
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse57Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part25 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part26))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part25 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part26)))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part25_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_part26_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse57_subset
end ProofLab.Erdos1011N41
