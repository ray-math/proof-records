import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse31Part0
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse31 : List Erdos1011Row := erdos1011LP_n41_s10a5l5_R253J101t2_sparse31_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse31_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse31, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse31_part0 at hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse31_part0_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse31_subset
end ProofLab.Erdos1011N41
