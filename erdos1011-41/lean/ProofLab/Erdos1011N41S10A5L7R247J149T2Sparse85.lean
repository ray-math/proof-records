import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse85Part0
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse85 : List Erdos1011Row := erdos1011LP_n41_s10a5l7_R247J149t2_sparse85_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse85_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse85, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse85_part0 at hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse85_part0_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse85_subset
end ProofLab.Erdos1011N41
