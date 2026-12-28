import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse111Part0
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse111Part1
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse111Part2
import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse111Part3
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse111 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part14 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part15)))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse111, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part0 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part1 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part2 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part3 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part4 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part5 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part6 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part7 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part8 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part9 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part10 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part11 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part12 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part13 ++ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part14 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part15))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part14_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_part15_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse111_subset
end ProofLab.Erdos1011N41
