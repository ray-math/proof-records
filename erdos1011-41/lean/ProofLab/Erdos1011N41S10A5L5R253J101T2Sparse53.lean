import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse53Part0
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse53Part1
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse53Part2
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse53Part3
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse53Part4
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse53Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse53 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part17 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part18 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part19 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part20 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part21 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part22 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part23)))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse53, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part17 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part18 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part19 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part20 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part21 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part22 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part23))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part22_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_part23_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse53_subset
end ProofLab.Erdos1011N41
