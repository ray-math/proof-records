import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse92Part0
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse92 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_part0 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_part1)
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse92, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_part0 ++ erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_part1) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_part0_sub r h
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_part1_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse92_subset
end ProofLab.Erdos1011N41
