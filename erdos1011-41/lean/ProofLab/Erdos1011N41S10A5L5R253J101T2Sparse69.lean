import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse69Part0
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse69Part1
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse69Part2
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse69Part3
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse69Part4
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse69Part5
import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse69Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse69 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part17 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part18 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part19 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part20 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part21 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part22 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part23 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part24))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse69, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part9 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part10 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part11 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part12 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part13 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part14 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part15 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part16 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part17 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part18 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part19 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part20 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part21 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part22 ++ (erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part23 ++ erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part24)))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part23_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_part24_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse69_subset
end ProofLab.Erdos1011N41
