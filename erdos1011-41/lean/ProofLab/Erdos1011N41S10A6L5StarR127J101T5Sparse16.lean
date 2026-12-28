import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse16Part0
namespace ProofLab.Erdos1011N41
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse16 : List Erdos1011Row := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse16_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse16_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse16, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse16_part0 at hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse16_part0_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse16_subset
end ProofLab.Erdos1011N41
