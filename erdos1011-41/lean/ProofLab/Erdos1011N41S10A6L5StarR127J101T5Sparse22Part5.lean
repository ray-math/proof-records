import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse22_part20 : List Erdos1011Row := [⟨[(1321, (1 : Int)), (297, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1445, (1 : Int)), (421, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse22_part20_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse22_part20 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [27, 68] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse22_part20_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse22_part20, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse22_part20_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse22_part20_sub
end ProofLab.Erdos1011N41
