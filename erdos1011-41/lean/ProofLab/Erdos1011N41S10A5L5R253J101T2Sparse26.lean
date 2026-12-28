import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse26Part0
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse26Part1
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse26Part2
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse26Part3
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse26Part4
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse26 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part17 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse26, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part17 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part17_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_part18_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse26_subset
end ProofLab.Erdos1011N41
