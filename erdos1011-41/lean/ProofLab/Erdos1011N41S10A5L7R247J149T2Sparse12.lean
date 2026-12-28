import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse12Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse12Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse12Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse12Part3
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse12Part4
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse12Part5
import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse12Part6
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse12 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part23 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part24))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse12, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part14 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part15 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part16 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part17 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part18 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part19 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part20 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part21 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part22 ++ (erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part23 ++ erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part24)))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part23_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_part24_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse12_subset
end ProofLab.Erdos1011N41
