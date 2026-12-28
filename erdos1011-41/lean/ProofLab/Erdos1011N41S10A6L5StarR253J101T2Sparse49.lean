import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part5
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part6
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse49Part7
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part27 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part27 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28)))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part27_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_part28_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse49_subset
end ProofLab.Erdos1011N41
