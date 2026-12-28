import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse17Part0
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse17Part1
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse17Part2
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse17Part3
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse17Part4
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse17 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part17 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse17, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part17 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part17_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_part18_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse17_subset
end ProofLab.Erdos1011N41
