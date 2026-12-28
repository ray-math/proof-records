import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse42Part0
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse42Part1
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse42Part2
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse42Part3
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse42Part4
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse42Part5
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse42 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part17 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part18 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part19 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part20))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse42, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part17 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part18 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part19 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part20)))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part19_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_part20_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse42_subset
end ProofLab.Erdos1011N41
