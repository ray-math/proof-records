import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part5
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part6
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part7
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse67Part8
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part27 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part28 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part29 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part30 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part31 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part32 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part33 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part34))))))))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part27 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part28 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part29 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part30 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part31 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part32 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part33 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part34)))))))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part28_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part29_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part30_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part31_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part32_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part33_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_part34_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse67_subset
end ProofLab.Erdos1011N41
