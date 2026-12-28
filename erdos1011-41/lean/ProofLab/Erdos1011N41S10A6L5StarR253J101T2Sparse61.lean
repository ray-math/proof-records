import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse61Part0
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse61Part1
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse61Part2
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Sparse61Part3
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part14 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part15)))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part14 ++ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part15))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part14_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_part15_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse61_subset
end ProofLab.Erdos1011N41
