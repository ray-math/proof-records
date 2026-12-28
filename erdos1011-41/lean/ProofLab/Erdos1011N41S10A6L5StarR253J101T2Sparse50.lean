import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part3
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part4
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part5
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part6
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse50Part7
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part27 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part28 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part29 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part30))))))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part26 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part27 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part28 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part29 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part30)))))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part26_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part27_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part28_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part29_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_part30_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse50_subset
end ProofLab.Erdos1011N41
