import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part8 : List Erdos1011Row := [⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part8_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part9 : List Erdos1011Row := [⟨[(1325, (1 : Int)), (301, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part9_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part9 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [29, 62] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part9_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part8_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse3_part9_sub
end ProofLab.Erdos1011N41
