import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part5
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part6
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part7
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse20Part8
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part27 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part28 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part29 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part30 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part31 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part32 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part33)))))))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part27 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part28 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part29 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part30 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part31 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part32 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part33))))))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part28_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part29_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part30_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part31_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part32_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_part33_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse20_subset
end ProofLab.Erdos1011N41
